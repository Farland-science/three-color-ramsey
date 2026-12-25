import AffFaceRule
import AffTile00
import AffTile01
import AffTile02
import AffTile03
import AffTile04
import AffTile05
import AffTile06
import AffTile07
import AffTile08
import AffTile09
import AffTile10
import AffTile11
import AffTile12
import AffTile13
import AffTile14
import AffTile15
import AffTile16
import AffTile17
import AffTile18
import AffTile19
import AffTile20
import AffTile21
import AffTile22
import AffTile23
import AffTile24
import AffTile25
import AffTile26
import AffTile27
import AffTile28
import AffTile29

namespace Page.Affine

theorem faces : FacesClaim := by
  apply face_rule
  intro o i
  fin_cases o <;> fin_cases i
  · exact Box.cover00
  · exact Box.cover01
  · exact Box.cover02
  · exact Box.cover03
  · exact Box.cover04
  · exact Box.cover05
  · exact Box.cover06
  · exact Box.cover07
  · exact Box.cover08
  · exact Box.cover09
  · exact Box.cover10
  · exact Box.cover11
  · exact Box.cover12
  · exact Box.cover13
  · exact Box.cover14
  · exact Box.cover15
  · exact Box.cover16
  · exact Box.cover17
  · exact Box.cover18
  · exact Box.cover19
  · exact Box.cover20
  · exact Box.cover21
  · exact Box.cover22
  · exact Box.cover23
  · exact Box.cover24
  · exact Box.cover25
  · exact Box.cover26
  · exact Box.cover27
  · exact Box.cover28
  · exact Box.cover29

end Page.Affine
