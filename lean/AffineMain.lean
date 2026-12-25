module

public import AffineAssemble
public import AffineOrders
public import AffFaces

@[expose] public section

/-! The unconditional affine, finite diagonal and asymptotic theorems. -/
namespace Page.Affine

theorem simultaneous : ∀ i < 1414, Plane (realBook data i) := all_planes faces

theorem affine_bound : AffineClaim :=
  unequal_of_plane anchor (simultaneous 0 (by decide))

theorem three_orders : TripleOrderClaim := three_orders_from affine_bound

theorem five_planes : FivePlaneClaim := five_from_windows (all_windows faces)

theorem graph_rate : RateClaim := diagonal_rate affine_bound

theorem log_order : OrderClaim := log_from graph_rate

theorem ramsey : RamseyClaim := ramsey_from graph_rate

theorem root : RootClaim := root_from graph_rate

end Page.Affine
