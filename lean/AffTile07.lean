module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover07p2 : Certified face07.2 face07.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover07p3 : Certified face07.2 face07.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover07p4 : Certified face07.2 face07.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover07p6 : Certified face07.2 face07.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover07p7 : Certified face07.2 face07.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover07p8 : Certified face07.2 face07.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover07p10 : Certified face07.2 face07.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover07p12 : Certified face07.2 face07.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.box (-15) (-5) 64) (.box (-13) (-7) 64) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover07p13 : Certified face07.2 face07.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover07p14 : Certified face07.2 face07.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover07p15 : Certified face07.2 face07.1 (-5) (-1) 32 :=
  ⟨(.split (.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)) (.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.split (.box (-43) (-7) 256) (.box (-43) (-5) 256) (.box (-41) (-7) 256) (.box (-41) (-5) 256)) (.box (-21) (-1) 128)) (.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))) (.split (.split (.box (-39) (-7) 256) (.box (-39) (-5) 256) (.box (-37) (-7) 256) (.box (-37) (-5) 256)) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128))),by decide +kernel⟩

private theorem cover07d11 : Certified face07.2 face07.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover07p12 cover07p13 cover07p14 cover07p15

private theorem cover07p16 : Certified face07.2 face07.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover07p18 : Certified face07.2 face07.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover07p20 : Certified face07.2 face07.1 (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover07p21 : Certified face07.2 face07.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover07p22 : Certified face07.2 face07.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover07p24 : Certified face07.2 face07.1 (-11) (-3) 128 :=
  ⟨(.split (.box (-23) (-7) 256) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.box (-21) (-7) 256) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover07p25 : Certified face07.2 face07.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.split (.box (-43) (-7) 512) (.box (-43) (-5) 512) (.box (-41) (-7) 512) (.box (-41) (-5) 512)) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover07p26 : Certified face07.2 face07.1 (-9) (-3) 128 :=
  ⟨(.split (.box (-19) (-7) 256) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.box (-17) (-7) 256) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem cover07p27 : Certified face07.2 face07.1 (-9) (-1) 128 :=
  ⟨(.split (.split (.box (-39) (-7) 512) (.box (-39) (-5) 512) (.box (-37) (-7) 512) (.box (-37) (-5) 512)) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem cover07d23 : Certified face07.2 face07.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover07p24 cover07p25 cover07p26 cover07p27

private theorem cover07d19 : Certified face07.2 face07.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover07p20 cover07p21 cover07p22 cover07d23

private theorem cover07p28 : Certified face07.2 face07.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover07p30 : Certified face07.2 face07.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover07p32 : Certified face07.2 face07.1 (-7) (-3) 128 :=
  ⟨(.split (.box (-15) (-7) 256) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)) (.split (.box (-27) (-11) 512) (.box (-27) (-9) 512) (.box (-25) (-11) 512) (.box (-25) (-9) 512))),by decide +kernel⟩

private theorem cover07p33 : Certified face07.2 face07.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.split (.box (-31) (-3) 512) (.box (-31) (-1) 512) (.box (-29) (-3) 512) (.box (-29) (-1) 512)) (.split (.box (-27) (-7) 512) (.split (.box (-55) (-11) 1024) (.box (-55) (-9) 1024) (.box (-53) (-11) 1024) (.box (-53) (-9) 1024)) (.box (-25) (-7) 512) (.split (.box (-51) (-11) 1024) (.box (-51) (-9) 1024) (.box (-49) (-11) 1024) (.box (-49) (-9) 1024))) (.split (.box (-27) (-3) 512) (.box (-27) (-1) 512) (.box (-25) (-3) 512) (.box (-25) (-1) 512))),by decide +kernel⟩

private theorem cover07p34 : Certified face07.2 face07.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.box (-23) (-9) 512) (.box (-21) (-11) 512) (.box (-21) (-9) 512)) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover07p36 : Certified face07.2 face07.1 (-11) (-3) 256 :=
  ⟨(.split (.split (.box (-47) (-15) 1024) (.box (-47) (-13) 1024) (.box (-45) (-15) 1024) (.box (-45) (-13) 1024)) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.split (.box (-43) (-15) 1024) (.box (-43) (-13) 1024) (.box (-41) (-15) 1024) (.box (-41) (-13) 1024)) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.box (-41) (-11) 1024) (.box (-41) (-9) 1024))),by decide +kernel⟩

private theorem cover07p37 : Certified face07.2 face07.1 (-11) (-1) 256 :=
  ⟨(.split (.split (.box (-47) (-7) 1024) (.box (-47) (-5) 1024) (.box (-45) (-7) 1024) (.box (-45) (-5) 1024)) (.box (-23) (-1) 512) (.split (.box (-43) (-7) 1024) (.box (-43) (-5) 1024) (.box (-41) (-7) 1024) (.box (-41) (-5) 1024)) (.box (-21) (-1) 512)),by decide +kernel⟩

private theorem cover07p38 : Certified face07.2 face07.1 (-9) (-3) 256 :=
  ⟨(.split (.split (.box (-39) (-15) 1024) (.box (-39) (-13) 1024) (.box (-37) (-15) 1024) (.box (-37) (-13) 1024)) (.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.box (-37) (-11) 1024) (.box (-37) (-9) 1024)) (.split (.box (-35) (-15) 1024) (.box (-35) (-13) 1024) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)) (.split (.box (-35) (-11) 1024) (.box (-35) (-9) 1024) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))),by decide +kernel⟩

private theorem cover07p39 : Certified face07.2 face07.1 (-9) (-1) 256 :=
  ⟨(.split (.split (.box (-39) (-7) 1024) (.box (-39) (-5) 1024) (.box (-37) (-7) 1024) (.box (-37) (-5) 1024)) (.box (-19) (-1) 512) (.split (.box (-35) (-7) 1024) (.box (-35) (-5) 1024) (.box (-33) (-7) 1024) (.box (-33) (-5) 1024)) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover07d35 : Certified face07.2 face07.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover07p36 cover07p37 cover07p38 cover07p39

private theorem cover07d31 : Certified face07.2 face07.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover07p32 cover07p33 cover07p34 cover07d35

private theorem cover07p40 : Certified face07.2 face07.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover07p42 : Certified face07.2 face07.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.split (.box (-19) (-19) 1024) (.box (-19) (-17) 1024) (.box (-17) (-19) 1024) (.box (-17) (-17) 1024)))),by decide +kernel⟩

private theorem cover07p44 : Certified face07.2 face07.1 (-7) (-3) 256 :=
  ⟨(.split (.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.box (-25) (-11) 1024) (.box (-25) (-9) 1024))),by decide +kernel⟩

private theorem cover07p45 : Certified face07.2 face07.1 (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.box (-13) (-3) 512) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover07p46 : Certified face07.2 face07.1 (-5) (-3) 256 :=
  ⟨(.split (.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)) (.split (.box (-23) (-11) 1024) (.box (-23) (-9) 1024) (.box (-21) (-11) 1024) (.box (-21) (-9) 1024)) (.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)) (.split (.box (-19) (-11) 1024) (.box (-19) (-9) 1024) (.box (-17) (-11) 1024) (.box (-17) (-9) 1024))),by decide +kernel⟩

private theorem cover07p47 : Certified face07.2 face07.1 (-5) (-1) 256 :=
  ⟨(.split (.box (-11) (-3) 512) (.box (-11) (-1) 512) (.box (-9) (-3) 512) (.box (-9) (-1) 512)),by decide +kernel⟩

private theorem cover07d43 : Certified face07.2 face07.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover07p44 cover07p45 cover07p46 cover07p47

private theorem cover07p48 : Certified face07.2 face07.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover07p50 : Certified face07.2 face07.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.box (-15) (-9) 1024) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover07p51 : Certified face07.2 face07.1 (-3) (-1) 256 :=
  ⟨(.split (.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)) (.box (-7) (-1) 512) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem cover07p52 : Certified face07.2 face07.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover07p54 : Certified face07.2 face07.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover07p55 : Certified face07.2 face07.1 (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.box (-9) (-5) 2048)) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.box (-9) (-3) 2048) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover07p56 : Certified face07.2 face07.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.box (-3) (-5) 1024) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover07p58 : Certified face07.2 face07.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover07p60 : Certified face07.2 face07.1 (-7) (-3) 2048 :=
  ⟨(.split (.box (-15) (-7) 4096) (.box (-15) (-5) 4096) (.split (.box (-27) (-15) 8192) (.box (-27) (-13) 8192) (.box (-25) (-15) 8192) (.box (-25) (-13) 8192)) (.box (-13) (-5) 4096)),by decide +kernel⟩

private theorem cover07p61 : Certified face07.2 face07.1 (-7) (-1) 2048 :=
  ⟨(.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)),by decide +kernel⟩

private theorem cover07p62 : Certified face07.2 face07.1 (-5) (-3) 2048 :=
  ⟨(.split (.box (-11) (-7) 4096) (.split (.box (-23) (-11) 8192) (.box (-23) (-9) 8192) (.box (-21) (-11) 8192) (.box (-21) (-9) 8192)) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)),by decide +kernel⟩

private theorem cover07p63 : Certified face07.2 face07.1 (-5) (-1) 2048 :=
  ⟨(.split (.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.box (-21) (-7) 8192) (.box (-21) (-5) 8192)) (.box (-11) (-1) 4096) (.split (.box (-19) (-7) 8192) (.box (-19) (-5) 8192) (.box (-17) (-7) 8192) (.box (-17) (-5) 8192)) (.split (.box (-19) (-3) 8192) (.box (-19) (-1) 8192) (.box (-17) (-3) 8192) (.split (.box (-35) (-3) 16384) (.box (-35) (-1) 16384) (.box (-33) (-3) 16384) (.box (-33) (-1) 16384)))),by decide +kernel⟩

private theorem cover07d59 : Certified face07.2 face07.1 (-3) (-1) 1024 :=
  merge (-3) (-1) 1024 cover07p60 cover07p61 cover07p62 cover07p63

private theorem cover07p64 : Certified face07.2 face07.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover07p65 : Certified face07.2 face07.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.split (.box (-15) (-3) 8192) (.box (-15) (-1) 8192) (.box (-13) (-3) 8192) (.box (-13) (-1) 8192)) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover07d57 : Certified face07.2 face07.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover07p58 cover07d59 cover07p64 cover07p65

private theorem cover07d53 : Certified face07.2 face07.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover07p54 cover07p55 cover07p56 cover07d57

private theorem cover07d49 : Certified face07.2 face07.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover07p50 cover07p51 cover07p52 cover07d53

private theorem cover07d41 : Certified face07.2 face07.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover07p42 cover07d43 cover07p48 cover07d49

private theorem cover07d29 : Certified face07.2 face07.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover07p30 cover07d31 cover07p40 cover07d41

private theorem cover07d17 : Certified face07.2 face07.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover07p18 cover07d19 cover07p28 cover07d29

private theorem cover07d9 : Certified face07.2 face07.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover07p10 cover07d11 cover07p16 cover07d17

private theorem cover07d5 : Certified face07.2 face07.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover07p6 cover07p7 cover07p8 cover07d9

private theorem cover07d1 : Certified face07.2 face07.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover07p2 cover07p3 cover07p4 cover07d5

private theorem cover07p67 : Certified face07.2 face07.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover07p68 : Certified face07.2 face07.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover07p70 : Certified face07.2 face07.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.box (-5) 1 16) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover07p71 : Certified face07.2 face07.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover07p73 : Certified face07.2 face07.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover07p74 : Certified face07.2 face07.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover07p76 : Certified face07.2 face07.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover07p77 : Certified face07.2 face07.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover07p80 : Certified face07.2 face07.1 (-7) 1 128 :=
  ⟨(.split (.box (-15) 1 256) (.box (-15) 3 256) (.split (.box (-27) 1 512) (.box (-27) 3 512) (.box (-25) 1 512) (.box (-25) 3 512)) (.split (.box (-27) 5 512) (.box (-27) 7 512) (.box (-25) 5 512) (.box (-25) 7 512))),by decide +kernel⟩

private theorem cover07p81 : Certified face07.2 face07.1 (-7) 3 128 :=
  ⟨(.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)),by decide +kernel⟩

private theorem cover07p82 : Certified face07.2 face07.1 (-5) 1 128 :=
  ⟨(.split (.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)) (.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.box (-17) 3 512)) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))),by decide +kernel⟩

private theorem cover07p83 : Certified face07.2 face07.1 (-5) 3 128 :=
  ⟨(.split (.box (-11) 5 256) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.box (-9) 7 256)),by decide +kernel⟩

private theorem cover07d79 : Certified face07.2 face07.1 (-3) 1 64 :=
  merge (-3) 1 64 cover07p80 cover07p81 cover07p82 cover07p83

private theorem cover07p84 : Certified face07.2 face07.1 (-3) 3 64 :=
  ⟨(.box (-3) 3 64),by decide +kernel⟩

private theorem cover07p87 : Certified face07.2 face07.1 (-7) 1 256 :=
  ⟨(.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.split (.box (-27) 5 1024) (.box (-27) 7 1024) (.box (-25) 5 1024) (.box (-25) 7 1024))),by decide +kernel⟩

private theorem cover07p88 : Certified face07.2 face07.1 (-7) 3 256 :=
  ⟨(.split (.box (-15) 5 512) (.box (-15) 7 512) (.split (.box (-27) 9 1024) (.box (-27) 11 1024) (.box (-25) 9 1024) (.box (-25) 11 1024)) (.box (-13) 7 512)),by decide +kernel⟩

private theorem cover07p89 : Certified face07.2 face07.1 (-5) 1 256 :=
  ⟨(.split (.box (-11) 1 512) (.split (.box (-23) 5 1024) (.box (-23) 7 1024) (.box (-21) 5 1024) (.box (-21) 7 1024)) (.box (-9) 1 512) (.box (-9) 3 512)),by decide +kernel⟩

private theorem cover07p90 : Certified face07.2 face07.1 (-5) 3 256 :=
  ⟨(.split (.split (.box (-23) 9 1024) (.box (-23) 11 1024) (.box (-21) 9 1024) (.box (-21) 11 1024)) (.split (.box (-23) 13 1024) (.box (-23) 15 1024) (.box (-21) 13 1024) (.box (-21) 15 1024)) (.split (.box (-19) 9 1024) (.box (-19) 11 1024) (.box (-17) 9 1024) (.box (-17) 11 1024)) (.box (-9) 7 512)),by decide +kernel⟩

private theorem cover07d86 : Certified face07.2 face07.1 (-3) 1 128 :=
  merge (-3) 1 128 cover07p87 cover07p88 cover07p89 cover07p90

private theorem cover07p91 : Certified face07.2 face07.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.box (-7) 7 256) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.box (-5) 7 256)),by decide +kernel⟩

private theorem cover07p93 : Certified face07.2 face07.1 (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.box (-5) 3 512)),by decide +kernel⟩

private theorem cover07p94 : Certified face07.2 face07.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem cover07p96 : Certified face07.2 face07.1 (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem cover07p97 : Certified face07.2 face07.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover07p99 : Certified face07.2 face07.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.split (.box (-19) 1 8192) (.box (-19) 3 8192) (.split (.box (-35) 1 16384) (.box (-35) 3 16384) (.box (-33) 1 16384) (.box (-33) 3 16384)) (.box (-17) 3 8192)) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem cover07p100 : Certified face07.2 face07.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover07p102 : Certified face07.2 face07.1 (-3) 1 2048 :=
  ⟨(.split (.split (.split (.box (-31) 1 16384) (.box (-31) 3 16384) (.box (-29) 1 16384) (.box (-29) 3 16384)) (.split (.box (-31) 5 16384) (.box (-31) 7 16384) (.box (-29) 5 16384) (.box (-29) 7 16384)) (.box (-13) 1 8192) (.box (-13) 3 8192)) (.split (.split (.box (-31) 9 16384) (.box (-31) 11 16384) (.box (-29) 9 16384) (.box (-29) 11 16384)) (.box (-15) 7 8192) (.split (.box (-27) 9 16384) (.box (-27) 11 16384) (.box (-25) 9 16384) (.box (-25) 11 16384)) (.split (.box (-27) 13 16384) (.box (-27) 15 16384) (.box (-25) 13 16384) (.box (-25) 15 16384))) (.box (-5) 1 4096) (.split (.box (-11) 5 8192) (.box (-11) 7 8192) (.box (-9) 5 8192) (.box (-9) 7 8192))),by decide +kernel⟩

private theorem cover07p103 : Certified face07.2 face07.1 (-3) 3 2048 :=
  ⟨(.split (.split (.box (-15) 9 8192) (.box (-15) 11 8192) (.box (-13) 9 8192) (.box (-13) 11 8192)) (.box (-7) 7 4096) (.split (.split (.box (-23) 17 16384) (.box (-23) 19 16384) (.box (-21) 17 16384) (.box (-21) 19 16384)) (.split (.box (-23) 21 16384) (.box (-23) 23 16384) (.box (-21) 21 16384) (.box (-21) 23 16384)) (.box (-9) 9 8192) (.split (.box (-19) 21 16384) (.box (-19) 23 16384) (.box (-17) 21 16384) (.box (-17) 23 16384))) (.split (.box (-11) 13 8192) (.box (-11) 15 8192) (.split (.box (-19) 25 16384) (.box (-19) 27 16384) (.box (-17) 25 16384) (.box (-17) 27 16384)) (.box (-9) 15 8192))),by decide +kernel⟩

private theorem cover07p104 : Certified face07.2 face07.1 (-1) 1 2048 :=
  ⟨(.split (.box (-3) 1 4096) (.box (-3) 3 4096) (.box (-1) 1 4096) (.box (-1) 3 4096)),by decide +kernel⟩

private theorem cover07p105 : Certified face07.2 face07.1 (-1) 3 2048 :=
  ⟨(.split (.box (-3) 5 4096) (.split (.box (-7) 13 8192) (.box (-7) 15 8192) (.box (-5) 13 8192) (.box (-5) 15 8192)) (.box (-1) 5 4096) (.box (-1) 7 4096)),by decide +kernel⟩

private theorem cover07d101 : Certified face07.2 face07.1 (-1) 1 1024 :=
  merge (-1) 1 1024 cover07p102 cover07p103 cover07p104 cover07p105

private theorem cover07p107 : Certified face07.2 face07.1 (-3) 5 2048 :=
  ⟨(.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.split (.box (-11) 17 8192) (.box (-11) 19 8192) (.box (-9) 17 8192) (.box (-9) 19 8192)) (.box (-5) 11 4096)),by decide +kernel⟩

private theorem cover07p108 : Certified face07.2 face07.1 (-3) 7 2048 :=
  ⟨(.box (-3) 7 2048),by decide +kernel⟩

private theorem cover07p109 : Certified face07.2 face07.1 (-1) 5 2048 :=
  ⟨(.split (.split (.split (.box (-15) 33 16384) (.box (-15) 35 16384) (.box (-13) 33 16384) (.box (-13) 35 16384)) (.box (-7) 19 8192) (.box (-5) 17 8192) (.box (-5) 19 8192)) (.split (.box (-7) 21 8192) (.box (-7) 23 8192) (.box (-5) 21 8192) (.box (-5) 23 8192)) (.box (-1) 9 4096) (.split (.box (-3) 21 8192) (.box (-3) 23 8192) (.box (-1) 21 8192) (.box (-1) 23 8192))),by decide +kernel⟩

private theorem cover07p110 : Certified face07.2 face07.1 (-1) 7 2048 :=
  ⟨(.split (.split (.box (-7) 25 8192) (.box (-7) 27 8192) (.box (-5) 25 8192) (.box (-5) 27 8192)) (.box (-3) 15 4096) (.split (.box (-3) 25 8192) (.box (-3) 27 8192) (.box (-1) 25 8192) (.box (-1) 27 8192)) (.split (.box (-3) 29 8192) (.box (-3) 31 8192) (.box (-1) 29 8192) (.box (-1) 31 8192))),by decide +kernel⟩

private theorem cover07d106 : Certified face07.2 face07.1 (-1) 3 1024 :=
  merge (-1) 3 1024 cover07p107 cover07p108 cover07p109 cover07p110

private theorem cover07d98 : Certified face07.2 face07.1 (-1) 1 512 :=
  merge (-1) 1 512 cover07p99 cover07p100 cover07d101 cover07d106

private theorem cover07p111 : Certified face07.2 face07.1 (-1) 3 512 :=
  ⟨(.split (.box (-3) 5 1024) (.box (-3) 7 1024) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.split (.box (-3) 33 8192) (.box (-3) 35 8192) (.box (-1) 33 8192) (.box (-1) 35 8192)) (.split (.box (-3) 37 8192) (.box (-3) 39 8192) (.box (-1) 37 8192) (.box (-1) 39 8192))) (.split (.box (-3) 21 4096) (.box (-3) 23 4096) (.box (-1) 21 4096) (.box (-1) 23 4096))) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover07d95 : Certified face07.2 face07.1 (-1) 1 256 :=
  merge (-1) 1 256 cover07p96 cover07p97 cover07d98 cover07p111

private theorem cover07p112 : Certified face07.2 face07.1 (-1) 3 256 :=
  ⟨(.split (.box (-3) 5 512) (.box (-3) 7 512) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.box (-1) 9 1024) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover07d92 : Certified face07.2 face07.1 (-1) 1 128 :=
  merge (-1) 1 128 cover07p93 cover07p94 cover07d95 cover07p112

private theorem cover07p114 : Certified face07.2 face07.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover07p115 : Certified face07.2 face07.1 (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem cover07p116 : Certified face07.2 face07.1 (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.split (.box (-3) 37 2048) (.box (-3) 39 2048) (.box (-1) 37 2048) (.box (-1) 39 2048))) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover07p117 : Certified face07.2 face07.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.split (.box (-3) 49 2048) (.box (-3) 51 2048) (.box (-1) 49 2048) (.box (-1) 51 2048)) (.split (.box (-3) 53 2048) (.box (-3) 55 2048) (.box (-1) 53 2048) (.box (-1) 55 2048))) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover07d113 : Certified face07.2 face07.1 (-1) 3 128 :=
  merge (-1) 3 128 cover07p114 cover07p115 cover07p116 cover07p117

private theorem cover07d85 : Certified face07.2 face07.1 (-1) 1 64 :=
  merge (-1) 1 64 cover07d86 cover07p91 cover07d92 cover07d113

private theorem cover07p118 : Certified face07.2 face07.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover07d78 : Certified face07.2 face07.1 (-1) 1 32 :=
  merge (-1) 1 32 cover07d79 cover07p84 cover07d85 cover07p118

private theorem cover07p119 : Certified face07.2 face07.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover07d75 : Certified face07.2 face07.1 (-1) 1 16 :=
  merge (-1) 1 16 cover07p76 cover07p77 cover07d78 cover07p119

private theorem cover07p120 : Certified face07.2 face07.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover07d72 : Certified face07.2 face07.1 (-1) 1 8 :=
  merge (-1) 1 8 cover07p73 cover07p74 cover07d75 cover07p120

private theorem cover07p121 : Certified face07.2 face07.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover07d69 : Certified face07.2 face07.1 (-1) 1 4 :=
  merge (-1) 1 4 cover07p70 cover07p71 cover07d72 cover07p121

private theorem cover07p122 : Certified face07.2 face07.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover07d66 : Certified face07.2 face07.1 (-1) 1 2 :=
  merge (-1) 1 2 cover07p67 cover07p68 cover07d69 cover07p122

private theorem cover07p124 : Certified face07.2 face07.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover07p126 : Certified face07.2 face07.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover07p128 : Certified face07.2 face07.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover07p130 : Certified face07.2 face07.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover07p131 : Certified face07.2 face07.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover07p132 : Certified face07.2 face07.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover07p133 : Certified face07.2 face07.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover07d129 : Certified face07.2 face07.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover07p130 cover07p131 cover07p132 cover07p133

private theorem cover07p134 : Certified face07.2 face07.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover07p135 : Certified face07.2 face07.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover07d127 : Certified face07.2 face07.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover07p128 cover07d129 cover07p134 cover07p135

private theorem cover07p136 : Certified face07.2 face07.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover07p137 : Certified face07.2 face07.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover07d125 : Certified face07.2 face07.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover07p126 cover07d127 cover07p136 cover07p137

private theorem cover07p138 : Certified face07.2 face07.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover07p139 : Certified face07.2 face07.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover07d123 : Certified face07.2 face07.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover07p124 cover07d125 cover07p138 cover07p139

private theorem cover07p148 : Certified face07.2 face07.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)) (.split (.box 1 13 4096) (.split (.box 1 29 8192) (.box 1 31 8192) (.box 3 29 8192) (.box 3 31 8192)) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover07p151 : Certified face07.2 face07.1 1 9 2048 :=
  ⟨(.split (.split (.box 1 33 8192) (.box 1 35 8192) (.box 3 33 8192) (.box 3 35 8192)) (.split (.box 1 37 8192) (.box 1 39 8192) (.box 3 37 8192) (.box 3 39 8192)) (.box 3 17 4096) (.box 3 19 4096)),by decide +kernel⟩

private theorem cover07p152 : Certified face07.2 face07.1 1 11 2048 :=
  ⟨(.split (.split (.box 1 41 8192) (.box 1 43 8192) (.box 3 41 8192) (.box 3 43 8192)) (.split (.box 1 45 8192) (.box 1 47 8192) (.box 3 45 8192) (.box 3 47 8192)) (.split (.box 5 41 8192) (.box 5 43 8192) (.box 7 41 8192) (.box 7 43 8192)) (.split (.box 5 45 8192) (.box 5 47 8192) (.box 7 45 8192) (.box 7 47 8192))),by decide +kernel⟩

private theorem cover07p153 : Certified face07.2 face07.1 3 9 2048 :=
  ⟨(.split (.box 5 17 4096) (.box 5 19 4096) (.box 7 17 4096) (.box 7 19 4096)),by decide +kernel⟩

private theorem cover07p154 : Certified face07.2 face07.1 3 11 2048 :=
  ⟨(.split (.box 5 21 4096) (.box 5 23 4096) (.box 7 21 4096) (.box 7 23 4096)),by decide +kernel⟩

private theorem cover07d150 : Certified face07.2 face07.1 1 5 1024 :=
  merge 1 5 1024 cover07p151 cover07p152 cover07p153 cover07p154

private theorem cover07p156 : Certified face07.2 face07.1 1 13 2048 :=
  ⟨(.split (.split (.box 1 49 8192) (.box 1 51 8192) (.box 3 49 8192) (.box 3 51 8192)) (.box 1 27 4096) (.split (.box 5 49 8192) (.box 5 51 8192) (.box 7 49 8192) (.box 7 51 8192)) (.split (.box 5 53 8192) (.box 5 55 8192) (.box 7 53 8192) (.box 7 55 8192))),by decide +kernel⟩

private theorem cover07p157 : Certified face07.2 face07.1 1 15 2048 :=
  ⟨(.split (.box 1 29 4096) (.box 1 31 4096) (.split (.box 5 57 8192) (.box 5 59 8192) (.box 7 57 8192) (.box 7 59 8192)) (.box 3 31 4096)),by decide +kernel⟩

private theorem cover07p158 : Certified face07.2 face07.1 3 13 2048 :=
  ⟨(.split (.box 5 25 4096) (.split (.box 9 53 8192) (.box 9 55 8192) (.box 11 53 8192) (.box 11 55 8192)) (.box 7 25 4096) (.box 7 27 4096)),by decide +kernel⟩

private theorem cover07p159 : Certified face07.2 face07.1 3 15 2048 :=
  ⟨(.split (.split (.box 9 57 8192) (.box 9 59 8192) (.box 11 57 8192) (.box 11 59 8192)) (.split (.box 9 61 8192) (.box 9 63 8192) (.box 11 61 8192) (.box 11 63 8192)) (.box 7 29 4096) (.box 7 31 4096)),by decide +kernel⟩

private theorem cover07d155 : Certified face07.2 face07.1 1 7 1024 :=
  merge 1 7 1024 cover07p156 cover07p157 cover07p158 cover07p159

private theorem cover07p160 : Certified face07.2 face07.1 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem cover07p161 : Certified face07.2 face07.1 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem cover07d149 : Certified face07.2 face07.1 1 3 512 :=
  merge 1 3 512 cover07d150 cover07d155 cover07p160 cover07p161

private theorem cover07p162 : Certified face07.2 face07.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover07p163 : Certified face07.2 face07.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover07d147 : Certified face07.2 face07.1 1 1 256 :=
  merge 1 1 256 cover07p148 cover07d149 cover07p162 cover07p163

private theorem cover07p166 : Certified face07.2 face07.1 1 9 1024 :=
  ⟨(.split (.split (.box 1 33 4096) (.box 1 35 4096) (.box 3 33 4096) (.box 3 35 4096)) (.split (.box 1 37 4096) (.box 1 39 4096) (.box 3 37 4096) (.box 3 39 4096)) (.split (.split (.box 9 65 8192) (.box 9 67 8192) (.box 11 65 8192) (.box 11 67 8192)) (.box 5 35 4096) (.box 7 33 4096) (.box 7 35 4096)) (.split (.box 5 37 4096) (.box 5 39 4096) (.box 7 37 4096) (.box 7 39 4096))),by decide +kernel⟩

private theorem cover07p167 : Certified face07.2 face07.1 1 11 1024 :=
  ⟨(.split (.box 1 21 2048) (.box 1 23 2048) (.split (.box 5 41 4096) (.box 5 43 4096) (.box 7 41 4096) (.box 7 43 4096)) (.split (.box 5 45 4096) (.box 5 47 4096) (.box 7 45 4096) (.box 7 47 4096))),by decide +kernel⟩

private theorem cover07p168 : Certified face07.2 face07.1 3 9 1024 :=
  ⟨(.split (.split (.box 9 33 4096) (.box 9 35 4096) (.box 11 33 4096) (.box 11 35 4096)) (.split (.box 9 37 4096) (.box 9 39 4096) (.box 11 37 4096) (.box 11 39 4096)) (.box 7 17 2048) (.box 7 19 2048)),by decide +kernel⟩

private theorem cover07p169 : Certified face07.2 face07.1 3 11 1024 :=
  ⟨(.split (.split (.box 9 41 4096) (.box 9 43 4096) (.box 11 41 4096) (.box 11 43 4096)) (.split (.box 9 45 4096) (.box 9 47 4096) (.box 11 45 4096) (.box 11 47 4096)) (.box 7 21 2048) (.box 7 23 2048)),by decide +kernel⟩

private theorem cover07d165 : Certified face07.2 face07.1 1 5 512 :=
  merge 1 5 512 cover07p166 cover07p167 cover07p168 cover07p169

private theorem cover07p170 : Certified face07.2 face07.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.split (.box 5 49 4096) (.box 5 51 4096) (.box 7 49 4096) (.box 7 51 4096)) (.split (.box 5 53 4096) (.box 5 55 4096) (.box 7 53 4096) (.box 7 55 4096))) (.split (.box 1 29 2048) (.box 1 31 2048) (.split (.box 5 57 4096) (.box 5 59 4096) (.box 7 57 4096) (.box 7 59 4096)) (.split (.box 5 61 4096) (.box 5 63 4096) (.box 7 61 4096) (.box 7 63 4096))) (.split (.split (.box 9 49 4096) (.box 9 51 4096) (.box 11 49 4096) (.box 11 51 4096)) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover07p171 : Certified face07.2 face07.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover07p172 : Certified face07.2 face07.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover07d164 : Certified face07.2 face07.1 1 3 256 :=
  merge 1 3 256 cover07d165 cover07p170 cover07p171 cover07p172

private theorem cover07p173 : Certified face07.2 face07.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover07p174 : Certified face07.2 face07.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover07d146 : Certified face07.2 face07.1 1 1 128 :=
  merge 1 1 128 cover07d147 cover07d164 cover07p173 cover07p174

private theorem cover07p177 : Certified face07.2 face07.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.split (.box 5 73 4096) (.box 5 75 4096) (.box 7 73 4096) (.box 7 75 4096)) (.split (.box 5 77 4096) (.box 5 79 4096) (.box 7 77 4096) (.box 7 79 4096))) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover07p178 : Certified face07.2 face07.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.split (.box 5 81 4096) (.box 5 83 4096) (.box 7 81 4096) (.box 7 83 4096)) (.split (.box 5 85 4096) (.box 5 87 4096) (.box 7 85 4096) (.box 7 87 4096))) (.split (.box 1 45 2048) (.box 1 47 2048) (.split (.box 5 89 4096) (.box 5 91 4096) (.box 7 89 4096) (.box 7 91 4096)) (.split (.box 5 93 4096) (.box 5 95 4096) (.box 7 93 4096) (.box 7 95 4096))) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover07p179 : Certified face07.2 face07.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover07p180 : Certified face07.2 face07.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.split (.box 9 45 2048) (.box 9 47 2048) (.box 11 45 2048) (.box 11 47 2048)) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover07d176 : Certified face07.2 face07.1 1 5 256 :=
  merge 1 5 256 cover07p177 cover07p178 cover07p179 cover07p180

private theorem cover07p182 : Certified face07.2 face07.1 1 13 512 :=
  ⟨(.split (.split (.split (.box 1 97 4096) (.box 1 99 4096) (.box 3 97 4096) (.box 3 99 4096)) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover07p183 : Certified face07.2 face07.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover07p184 : Certified face07.2 face07.1 3 13 512 :=
  ⟨(.split (.split (.box 9 49 2048) (.box 9 51 2048) (.box 11 49 2048) (.box 11 51 2048)) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover07p185 : Certified face07.2 face07.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover07d181 : Certified face07.2 face07.1 1 7 256 :=
  merge 1 7 256 cover07p182 cover07p183 cover07p184 cover07p185

private theorem cover07p186 : Certified face07.2 face07.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover07p187 : Certified face07.2 face07.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover07d175 : Certified face07.2 face07.1 1 3 128 :=
  merge 1 3 128 cover07d176 cover07d181 cover07p186 cover07p187

private theorem cover07p188 : Certified face07.2 face07.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover07p189 : Certified face07.2 face07.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover07d145 : Certified face07.2 face07.1 1 1 64 :=
  merge 1 1 64 cover07d146 cover07d175 cover07p188 cover07p189

private theorem cover07p190 : Certified face07.2 face07.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.split (.box 5 33 1024) (.box 5 35 1024) (.box 7 33 1024) (.box 7 35 1024)) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover07p191 : Certified face07.2 face07.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover07p192 : Certified face07.2 face07.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover07d144 : Certified face07.2 face07.1 1 1 32 :=
  merge 1 1 32 cover07d145 cover07p190 cover07p191 cover07p192

private theorem cover07p193 : Certified face07.2 face07.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover07p194 : Certified face07.2 face07.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover07p195 : Certified face07.2 face07.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover07d143 : Certified face07.2 face07.1 1 1 16 :=
  merge 1 1 16 cover07d144 cover07p193 cover07p194 cover07p195

private theorem cover07p196 : Certified face07.2 face07.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover07p197 : Certified face07.2 face07.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover07p198 : Certified face07.2 face07.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover07d142 : Certified face07.2 face07.1 1 1 8 :=
  merge 1 1 8 cover07d143 cover07p196 cover07p197 cover07p198

private theorem cover07p199 : Certified face07.2 face07.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover07p200 : Certified face07.2 face07.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover07p201 : Certified face07.2 face07.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover07d141 : Certified face07.2 face07.1 1 1 4 :=
  merge 1 1 4 cover07d142 cover07p199 cover07p200 cover07p201

private theorem cover07p202 : Certified face07.2 face07.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover07p203 : Certified face07.2 face07.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover07p204 : Certified face07.2 face07.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover07d140 : Certified face07.2 face07.1 1 1 2 :=
  merge 1 1 2 cover07d141 cover07p202 cover07p203 cover07p204

private theorem cover07d0 : Certified face07.2 face07.1 0 0 1 :=
  merge 0 0 1 cover07d1 cover07d66 cover07d123 cover07d140

theorem cover07 : Certified face07.2 face07.1 0 0 1 := cover07d0

end Page.Affine.Box
