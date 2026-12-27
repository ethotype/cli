import rules.SignerOnlyPayment

/-!
# What a proof of signer-only-payment gives to the checker

The rule has two inputs, the word in storage slot 0 and the wallet's signer. A proof for an
account shows that the rule holds for exactly the inputs that `evaluate` accepts, and the checker
computes `evaluate`. Nothing here mentions a contract.
-/

namespace SignerOnlyPayment

/-- The inputs for which the rule can hold: the signer is not zero and slot 0 holds it. -/
def evaluate (primary expected : Nat) : Bool := decide (expected ≠ 0 ∧ primary = expected)

end SignerOnlyPayment
