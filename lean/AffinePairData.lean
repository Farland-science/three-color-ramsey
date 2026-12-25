module

public import AffineBook
public import AffinePair
public import AffinePairChain
public import AffinePairRows1238
public import AffinePairRows1260
public import AffinePairRows1279
public import AffinePairRows1295
public import AffinePairRows1310
public import AffinePairRows1326
public import AffinePairRows1338
public import AffinePairRows1352
public import AffinePairRows1368
public import AffinePairRows1379
public import AffinePairRows1392
public import AffinePairRows1408

@[expose] public section

namespace Page.Affine

theorem pair_records :
    ∀ i : ℕ, 1238 ≤ i → i ≤ 1413 → PairProof data 1414 i := by
  have checked : dualRows data 1414 1238 1414 :=
    (dualAppend (dualAppend (dualAppend dualBlock1238
    (dualAppend dualBlock1260
    dualBlock1279))
    (dualAppend dualBlock1295
    (dualAppend dualBlock1310
    dualBlock1326)))
    (dualAppend (dualAppend dualBlock1338
    (dualAppend dualBlock1352
    dualBlock1368))
    (dualAppend dualBlock1379
    (dualAppend dualBlock1392
    dualBlock1408))))
  intro i hlo hhi
  exact checked i hlo (Nat.lt_succ_of_le hhi)

end Page.Affine
