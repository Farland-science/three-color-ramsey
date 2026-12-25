import TwinShape
import TwinTile0
import TwinTile1
import TwinTile2
import TwinTile3
import TwinTile4
import TwinTile5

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
