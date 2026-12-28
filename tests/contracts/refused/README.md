# Contracts that the exit rule has to refuse

An earlier form of [`right-to-exit`](../../../examples/wallet-rules/RightToExit.lean) accepted both. Each of them ignores everybody but the owner and seems to let the owner switch at once.

| Contract | What it does | What the rule had missed |
|---|---|---|
| `FarWrite` | Writes to the last address of memory after the switch, so every such call runs out of gas | The model ignored the addresses of memory |
| `LateStart` | Refuses every call before the time in storage slot 3, which its deployer sets | The rule assumed that slot 3 holds no future time |

[test-golden](../../lean/test-golden) proves that the rule is false for both.
