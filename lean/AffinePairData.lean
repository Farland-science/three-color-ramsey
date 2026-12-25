import AffineBook
import AffinePair
import AffinePairChain
import AffinePairRows1238
import AffinePairRows1260
import AffinePairRows1279
import AffinePairRows1295
import AffinePairRows1310
import AffinePairRows1326
import AffinePairRows1338
import AffinePairRows1352
import AffinePairRows1368
import AffinePairRows1379
import AffinePairRows1392
import AffinePairRows1408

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
