module

public import TwinShape
public import TwinTile0
public import TwinTile1
public import TwinTile2
public import TwinTile3
public import TwinTile4
public import TwinTile5

@[expose] public section

namespace Page.Twin

theorem shapes : ∀ i, Shape (polys i) := by
  intro i
  apply shape_of
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5

end Page.Twin
