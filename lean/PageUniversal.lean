import PageCommon
import PageMaximum
import PageTransfer
import PageSchur
import PageMoment
import PageDeviation
import PageShape
import PageGeneralTilt
import PageStandard
import PageEnvelope
import PageSingle
import AffineOffer
import PageTwinPower

/-! The three versions of the weighted comparison used in the proof.
Every claim here is uniform over the sizes of all row and column sets. -/
namespace Page

theorem universal : Common :=
  common ⟨maximum,norm_bound,transfer,gram,deviation moment,small_shift,
    general_tilt entropy_shape⟩

theorem standard_comparison : Standard := standard universal envelopes

theorem linear_comparison : OneClaim := one universal

theorem linear_offer : OfferClaim := offer linear_comparison

theorem pair_comparison : Twin.TwinClaim := Twin.twin universal

end Page
