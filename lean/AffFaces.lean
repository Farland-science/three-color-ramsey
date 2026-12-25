module

public import AffFaceRule
public import AffTile00
public import AffTile01
public import AffTile02
public import AffTile03
public import AffTile04
public import AffTile05
public import AffTile06
public import AffTile07
public import AffTile08
public import AffTile09
public import AffTile10
public import AffTile11
public import AffTile12
public import AffTile13
public import AffTile14
public import AffTile15
public import AffTile16
public import AffTile17
public import AffTile18
public import AffTile19
public import AffTile20
public import AffTile21
public import AffTile22
public import AffTile23
public import AffTile24
public import AffTile25
public import AffTile26
public import AffTile27
public import AffTile28
public import AffTile29

@[expose] public section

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
