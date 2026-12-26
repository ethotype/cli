import lib.Audit
import account.SignerOnlyPayment

/-!
What the theorem about the account rests on. See `lib/Audit.lean` for what the walk reports and
when it fails.
-/

-- The certificate and what Blanc's soundness theorems give for it.
#audit Account.cert_check Account.lifted Account.lifted_prefix

-- The statement of the rule alone.
#audit SignerOnlyPayment

-- The theorem.
#audit Account.signer_only_payment

#imports account.SignerOnlyPayment
