//! Check a rule about a smart contract's bytecode with a published proof, on your own machine.
#![deny(unsafe_code)]

mod bundle;
mod cache;
mod catalog;
mod cbor;
pub mod cli;
mod commands;
pub mod composition;
pub mod content;
mod display;
mod dnssec;
mod document;
mod domains;
mod ens;
pub mod error;
mod ethereum;
mod gateway;
mod http;
pub mod identity;
mod index;
mod inputs;
mod ipfs;
mod json;
mod lean;
mod library;
mod limits;
mod manual;
pub mod models;
mod notices;
mod pending;
mod project;
pub mod property_dag;
mod publication;
mod publisher;
mod resolver;
mod shared;
pub mod sys;
mod toolchain;
mod uint;
// Evidence::new serves the tests alone. Saying so in the file would give the checker a new ID, so that waits for the
// next change to the checker. This line then says that it is no longer needed.
#[cfg_attr(not(test), expect(dead_code))]
mod verifier;
mod world;

pub const VERSION: &str = env!("CARGO_PKG_VERSION");
