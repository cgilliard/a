//! A row's lists, as it's written: the same code makes a circuit's
//! constraints and its rows' words, and a row only says its lists once.
//! Making words, they go nowhere ([`Silent`]), so nothing allocates; making
//! the circuit, they're gathered and put on its bus ([`Gathered`]).

use crate::circuit::{Expr, Source, Sum, Symbolic};
use crate::field::F;

/// An element of a list as a row is written: words of the row, one after
/// another, or nothing.
pub type Part<'a, V> = Option<&'a [V]>;

/// Where a row puts its lists, as it's written.
pub trait Bus<V> {
	fn send(&mut self, list: &[Part<V>]);
	fn receive(&mut self, list: &[Part<V>]);
}

/// For a row's words: its lists are of no matter.
pub struct Silent;

impl<V> Bus<V> for Silent {
	fn send(&mut self, _: &[Part<V>]) {}
	fn receive(&mut self, _: &[Part<V>]) {}
}

/// For a row's constraints: its lists, gathered. Allocates: circuits are
/// made once.
#[derive(Default)]
pub struct Gathered {
	lists: Vec<(bool, Vec<Option<Vec<Expr>>>)>,
}

impl Bus<Expr> for Gathered {
	fn send(&mut self, list: &[Part<Expr>]) {
		let list = list.iter().map(|part| part.map(<[Expr]>::to_vec));
		self.lists.push((true, list.collect()));
	}

	fn receive(&mut self, list: &[Part<Expr>]) {
		let list = list.iter().map(|part| part.map(<[Expr]>::to_vec));
		self.lists.push((false, list.collect()));
	}
}

impl Gathered {
	/// Onto the bus of the circuit `symbolic` is making. The words of a part
	/// must be words of the row one after another, and four at the most.
	pub fn put(self, symbolic: &mut Symbolic) {
		for (sent, list) in self.lists {
			let sums = list.iter().map(|part| match part {
				None => Sum::constant(F::ZERO),
				Some(words) => {
					let at = symbolic.place(&words[0]);
					let follow = (0..)
						.zip(words)
						.all(|(after, word)| symbolic.place(word) == at + after);
					assert!(follow && words.len() <= 4, "words that aren't one element");
					Sum::of(Source::Row, at, words.len())
				}
			});
			match sent {
				true => symbolic.send(sums.collect()),
				false => symbolic.receive(sums.collect()),
			}
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::circuit::Ctx;

	#[test]
	#[should_panic(expected = "words that aren't one element")]
	fn a_part_of_words_apart() {
		let mut symbolic = Symbolic::new();
		let (a, _, b) = (symbolic.free(), symbolic.free(), symbolic.free());
		let mut gathered = Gathered::default();
		gathered.send(&[Some(&[a, b])]);
		gathered.put(&mut symbolic);
	}

	#[test]
	#[should_panic(expected = "words that aren't one element")]
	fn a_part_of_five() {
		let mut symbolic = Symbolic::new();
		let words: Vec<Expr> = (0..5).map(|_| symbolic.free()).collect();
		let mut gathered = Gathered::default();
		gathered.receive(&[Some(&words)]);
		gathered.put(&mut symbolic);
	}
}
