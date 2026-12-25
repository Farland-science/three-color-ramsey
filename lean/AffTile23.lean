module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover23p2 : Certified face23.2 face23.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover23p3 : Certified face23.2 face23.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover23p4 : Certified face23.2 face23.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover23p6 : Certified face23.2 face23.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover23p7 : Certified face23.2 face23.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover23p8 : Certified face23.2 face23.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover23p10 : Certified face23.2 face23.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover23p12 : Certified face23.2 face23.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.box (-13) (-7) 64) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover23p13 : Certified face23.2 face23.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover23p14 : Certified face23.2 face23.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover23p15 : Certified face23.2 face23.1 (-5) (-1) 32 :=
  ⟨(.split (.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.split (.box (-43) (-11) 256) (.box (-43) (-9) 256) (.box (-41) (-11) 256) (.box (-41) (-9) 256))) (.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)) (.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))) (.split (.split (.box (-39) (-7) 256) (.box (-39) (-5) 256) (.box (-37) (-7) 256) (.box (-37) (-5) 256)) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128))),by decide +kernel⟩

private theorem cover23d11 : Certified face23.2 face23.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover23p12 cover23p13 cover23p14 cover23p15

private theorem cover23p16 : Certified face23.2 face23.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover23p18 : Certified face23.2 face23.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover23p20 : Certified face23.2 face23.1 (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.box (-13) (-7) 128) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover23p21 : Certified face23.2 face23.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover23p22 : Certified face23.2 face23.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover23p23 : Certified face23.2 face23.1 (-5) (-1) 64 :=
  ⟨(.split (.split (.box (-23) (-7) 256) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.box (-21) (-7) 256) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))) (.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)) (.split (.box (-19) (-7) 256) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.box (-17) (-7) 256) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))) (.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256))),by decide +kernel⟩

private theorem cover23d19 : Certified face23.2 face23.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover23p20 cover23p21 cover23p22 cover23p23

private theorem cover23p24 : Certified face23.2 face23.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover23p26 : Certified face23.2 face23.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover23p28 : Certified face23.2 face23.1 (-7) (-3) 128 :=
  ⟨(.split (.box (-15) (-7) 256) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.box (-13) (-7) 256) (.split (.box (-27) (-11) 512) (.box (-27) (-9) 512) (.box (-25) (-11) 512) (.box (-25) (-9) 512))),by decide +kernel⟩

private theorem cover23p29 : Certified face23.2 face23.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.split (.box (-31) (-3) 512) (.box (-31) (-1) 512) (.box (-29) (-3) 512) (.box (-29) (-1) 512)) (.split (.box (-27) (-7) 512) (.box (-27) (-5) 512) (.split (.box (-51) (-15) 1024) (.box (-51) (-13) 1024) (.box (-49) (-15) 1024) (.box (-49) (-13) 1024)) (.split (.box (-51) (-11) 1024) (.box (-51) (-9) 1024) (.box (-49) (-11) 1024) (.box (-49) (-9) 1024))) (.split (.box (-27) (-3) 512) (.box (-27) (-1) 512) (.box (-25) (-3) 512) (.box (-25) (-1) 512))),by decide +kernel⟩

private theorem cover23p30 : Certified face23.2 face23.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.box (-23) (-9) 512) (.box (-21) (-11) 512) (.box (-21) (-9) 512)) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover23p32 : Certified face23.2 face23.1 (-11) (-3) 256 :=
  ⟨(.split (.split (.box (-47) (-15) 1024) (.box (-47) (-13) 1024) (.box (-45) (-15) 1024) (.box (-45) (-13) 1024)) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.split (.box (-43) (-15) 1024) (.box (-43) (-13) 1024) (.box (-41) (-15) 1024) (.box (-41) (-13) 1024)) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.box (-41) (-11) 1024) (.box (-41) (-9) 1024))),by decide +kernel⟩

private theorem cover23p33 : Certified face23.2 face23.1 (-11) (-1) 256 :=
  ⟨(.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.split (.box (-43) (-7) 1024) (.box (-43) (-5) 1024) (.box (-41) (-7) 1024) (.box (-41) (-5) 1024)) (.box (-21) (-1) 512)),by decide +kernel⟩

private theorem cover23p34 : Certified face23.2 face23.1 (-9) (-3) 256 :=
  ⟨(.split (.split (.box (-39) (-15) 1024) (.box (-39) (-13) 1024) (.box (-37) (-15) 1024) (.box (-37) (-13) 1024)) (.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.box (-37) (-11) 1024) (.box (-37) (-9) 1024)) (.split (.box (-35) (-15) 1024) (.box (-35) (-13) 1024) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)) (.split (.box (-35) (-11) 1024) (.split (.box (-71) (-19) 2048) (.box (-71) (-17) 2048) (.box (-69) (-19) 2048) (.box (-69) (-17) 2048)) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))),by decide +kernel⟩

private theorem cover23p35 : Certified face23.2 face23.1 (-9) (-1) 256 :=
  ⟨(.split (.split (.box (-39) (-7) 1024) (.box (-39) (-5) 1024) (.box (-37) (-7) 1024) (.box (-37) (-5) 1024)) (.box (-19) (-1) 512) (.split (.box (-35) (-7) 1024) (.box (-35) (-5) 1024) (.box (-33) (-7) 1024) (.box (-33) (-5) 1024)) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover23d31 : Certified face23.2 face23.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover23p32 cover23p33 cover23p34 cover23p35

private theorem cover23d27 : Certified face23.2 face23.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover23p28 cover23p29 cover23p30 cover23d31

private theorem cover23p36 : Certified face23.2 face23.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover23p38 : Certified face23.2 face23.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover23p40 : Certified face23.2 face23.1 (-7) (-3) 256 :=
  ⟨(.split (.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.box (-25) (-11) 1024) (.box (-25) (-9) 1024))),by decide +kernel⟩

private theorem cover23p41 : Certified face23.2 face23.1 (-7) (-1) 256 :=
  ⟨(.split (.split (.box (-31) (-7) 1024) (.box (-31) (-5) 1024) (.box (-29) (-7) 1024) (.box (-29) (-5) 1024)) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.box (-25) (-7) 1024) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover23p42 : Certified face23.2 face23.1 (-5) (-3) 256 :=
  ⟨(.split (.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)) (.split (.box (-23) (-11) 1024) (.box (-23) (-9) 1024) (.box (-21) (-11) 1024) (.box (-21) (-9) 1024)) (.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)) (.split (.box (-19) (-11) 1024) (.box (-19) (-9) 1024) (.box (-17) (-11) 1024) (.box (-17) (-9) 1024))),by decide +kernel⟩

private theorem cover23p43 : Certified face23.2 face23.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.box (-17) (-7) 1024) (.box (-17) (-5) 1024)) (.box (-9) (-1) 512)),by decide +kernel⟩

private theorem cover23d39 : Certified face23.2 face23.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover23p40 cover23p41 cover23p42 cover23p43

private theorem cover23p44 : Certified face23.2 face23.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover23p46 : Certified face23.2 face23.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.box (-15) (-9) 1024) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover23p47 : Certified face23.2 face23.1 (-3) (-1) 256 :=
  ⟨(.split (.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)) (.box (-7) (-1) 512) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem cover23p48 : Certified face23.2 face23.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover23p50 : Certified face23.2 face23.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.box (-5) (-5) 1024)),by decide +kernel⟩

private theorem cover23p51 : Certified face23.2 face23.1 (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.box (-19) (-9) 4096) (.box (-17) (-11) 4096) (.box (-17) (-9) 4096))) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.box (-9) (-3) 2048) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover23p52 : Certified face23.2 face23.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.box (-3) (-5) 1024) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover23p54 : Certified face23.2 face23.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.split (.box (-31) (-19) 8192) (.box (-31) (-17) 8192) (.box (-29) (-19) 8192) (.box (-29) (-17) 8192)) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover23p56 : Certified face23.2 face23.1 (-7) (-3) 2048 :=
  ⟨(.split (.split (.box (-31) (-15) 8192) (.box (-31) (-13) 8192) (.box (-29) (-15) 8192) (.box (-29) (-13) 8192)) (.box (-15) (-5) 4096) (.split (.split (.box (-55) (-31) 16384) (.box (-55) (-29) 16384) (.box (-53) (-31) 16384) (.box (-53) (-29) 16384)) (.box (-27) (-13) 8192) (.box (-25) (-15) 8192) (.split (.box (-51) (-27) 16384) (.box (-51) (-25) 16384) (.box (-49) (-27) 16384) (.box (-49) (-25) 16384))) (.split (.box (-27) (-11) 8192) (.box (-27) (-9) 8192) (.split (.box (-51) (-23) 16384) (.box (-51) (-21) 16384) (.box (-49) (-23) 16384) (.box (-49) (-21) 16384)) (.box (-25) (-9) 8192))),by decide +kernel⟩

private theorem cover23p57 : Certified face23.2 face23.1 (-7) (-1) 2048 :=
  ⟨(.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)),by decide +kernel⟩

private theorem cover23p58 : Certified face23.2 face23.1 (-5) (-3) 2048 :=
  ⟨(.split (.split (.box (-23) (-15) 8192) (.box (-23) (-13) 8192) (.box (-21) (-15) 8192) (.box (-21) (-13) 8192)) (.split (.split (.box (-47) (-23) 16384) (.box (-47) (-21) 16384) (.box (-45) (-23) 16384) (.box (-45) (-21) 16384)) (.split (.box (-47) (-19) 16384) (.box (-47) (-17) 16384) (.box (-45) (-19) 16384) (.box (-45) (-17) 16384)) (.box (-21) (-11) 8192) (.box (-21) (-9) 8192)) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)),by decide +kernel⟩

private theorem cover23p59 : Certified face23.2 face23.1 (-5) (-1) 2048 :=
  ⟨(.split (.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.split (.box (-43) (-15) 16384) (.box (-43) (-13) 16384) (.box (-41) (-15) 16384) (.box (-41) (-13) 16384)) (.box (-21) (-5) 8192)) (.box (-11) (-1) 4096) (.split (.box (-19) (-7) 8192) (.box (-19) (-5) 8192) (.box (-17) (-7) 8192) (.box (-17) (-5) 8192)) (.split (.box (-19) (-3) 8192) (.box (-19) (-1) 8192) (.box (-17) (-3) 8192) (.box (-17) (-1) 8192))),by decide +kernel⟩

private theorem cover23d55 : Certified face23.2 face23.1 (-3) (-1) 1024 :=
  merge (-3) (-1) 1024 cover23p56 cover23p57 cover23p58 cover23p59

private theorem cover23p60 : Certified face23.2 face23.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover23p61 : Certified face23.2 face23.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover23d53 : Certified face23.2 face23.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover23p54 cover23d55 cover23p60 cover23p61

private theorem cover23d49 : Certified face23.2 face23.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover23p50 cover23p51 cover23p52 cover23d53

private theorem cover23d45 : Certified face23.2 face23.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover23p46 cover23p47 cover23p48 cover23d49

private theorem cover23d37 : Certified face23.2 face23.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover23p38 cover23d39 cover23p44 cover23d45

private theorem cover23d25 : Certified face23.2 face23.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover23p26 cover23d27 cover23p36 cover23d37

private theorem cover23d17 : Certified face23.2 face23.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover23p18 cover23d19 cover23p24 cover23d25

private theorem cover23d9 : Certified face23.2 face23.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover23p10 cover23d11 cover23p16 cover23d17

private theorem cover23d5 : Certified face23.2 face23.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover23p6 cover23p7 cover23p8 cover23d9

private theorem cover23d1 : Certified face23.2 face23.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover23p2 cover23p3 cover23p4 cover23d5

private theorem cover23p63 : Certified face23.2 face23.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover23p64 : Certified face23.2 face23.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover23p66 : Certified face23.2 face23.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.box (-5) 1 16) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover23p67 : Certified face23.2 face23.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover23p69 : Certified face23.2 face23.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover23p70 : Certified face23.2 face23.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover23p72 : Certified face23.2 face23.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover23p73 : Certified face23.2 face23.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover23p76 : Certified face23.2 face23.1 (-7) 1 128 :=
  ⟨(.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)),by decide +kernel⟩

private theorem cover23p77 : Certified face23.2 face23.1 (-7) 3 128 :=
  ⟨(.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)),by decide +kernel⟩

private theorem cover23p78 : Certified face23.2 face23.1 (-5) 1 128 :=
  ⟨(.split (.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)) (.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.box (-17) 3 512)) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))),by decide +kernel⟩

private theorem cover23p79 : Certified face23.2 face23.1 (-5) 3 128 :=
  ⟨(.split (.split (.box (-23) 9 512) (.box (-23) 11 512) (.box (-21) 9 512) (.box (-21) 11 512)) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.box (-9) 7 256)),by decide +kernel⟩

private theorem cover23d75 : Certified face23.2 face23.1 (-3) 1 64 :=
  merge (-3) 1 64 cover23p76 cover23p77 cover23p78 cover23p79

private theorem cover23p80 : Certified face23.2 face23.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover23p83 : Certified face23.2 face23.1 (-7) 1 256 :=
  ⟨(.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)),by decide +kernel⟩

private theorem cover23p84 : Certified face23.2 face23.1 (-7) 3 256 :=
  ⟨(.split (.box (-15) 5 512) (.box (-15) 7 512) (.split (.box (-27) 9 1024) (.box (-27) 11 1024) (.box (-25) 9 1024) (.box (-25) 11 1024)) (.box (-13) 7 512)),by decide +kernel⟩

private theorem cover23p86 : Certified face23.2 face23.1 (-11) 1 512 :=
  ⟨(.box (-11) 1 512),by decide +kernel⟩

private theorem cover23p87 : Certified face23.2 face23.1 (-11) 3 512 :=
  ⟨(.split (.box (-23) 5 1024) (.box (-23) 7 1024) (.box (-21) 5 1024) (.box (-21) 7 1024)),by decide +kernel⟩

private theorem cover23p88 : Certified face23.2 face23.1 (-9) 1 512 :=
  ⟨(.box (-9) 1 512),by decide +kernel⟩

private theorem cover23p90 : Certified face23.2 face23.1 (-19) 5 1024 :=
  ⟨(.box (-19) 5 1024),by decide +kernel⟩

private theorem cover23p91 : Certified face23.2 face23.1 (-19) 7 1024 :=
  ⟨(.split (.box (-39) 13 2048) (.box (-39) 15 2048) (.box (-37) 13 2048) (.split (.box (-75) 29 4096) (.box (-75) 31 4096) (.box (-73) 29 4096) (.box (-73) 31 4096))),by decide +kernel⟩

private theorem cover23p92 : Certified face23.2 face23.1 (-17) 5 1024 :=
  ⟨(.box (-17) 5 1024),by decide +kernel⟩

private theorem cover23p94 : Certified face23.2 face23.1 (-35) 13 2048 :=
  ⟨(.box (-35) 13 2048),by decide +kernel⟩

private theorem cover23p95 : Certified face23.2 face23.1 (-35) 15 2048 :=
  ⟨(.split (.box (-71) 29 4096) (.split (.box (-143) 61 8192) (.box (-143) 63 8192) (.box (-141) 61 8192) (.box (-141) 63 8192)) (.box (-69) 29 4096) (.split (.box (-139) 61 8192) (.split (.box (-279) 125 16384) (.box (-279) 127 16384) (.box (-277) 125 16384) (.box (-277) 127 16384)) (.box (-137) 61 8192) (.split (.split (.box (-551) 249 32768) (.box (-551) 251 32768) (.box (-549) 249 32768) (.box (-549) 251 32768)) (.split (.box (-551) 253 32768) (.box (-551) 255 32768) (.box (-549) 253 32768) (.box (-549) 255 32768)) (.split (.box (-547) 249 32768) (.box (-547) 251 32768) (.box (-545) 249 32768) (.box (-545) 251 32768)) (.split (.box (-547) 253 32768) (.box (-547) 255 32768) (.box (-545) 253 32768) (.box (-545) 255 32768))))),by decide +kernel⟩

private theorem cover23p96 : Certified face23.2 face23.1 (-33) 13 2048 :=
  ⟨(.box (-33) 13 2048),by decide +kernel⟩

private theorem cover23p97 : Certified face23.2 face23.1 (-33) 15 2048 :=
  ⟨(.split (.box (-67) 29 4096) (.split (.box (-135) 61 8192) (.box (-135) 63 8192) (.box (-133) 61 8192) (.box (-133) 63 8192)) (.box (-65) 29 4096) (.box (-65) 31 4096)),by decide +kernel⟩

private theorem cover23d93 : Certified face23.2 face23.1 (-17) 7 1024 :=
  merge (-17) 7 1024 cover23p94 cover23p95 cover23p96 cover23p97

private theorem cover23d89 : Certified face23.2 face23.1 (-9) 3 512 :=
  merge (-9) 3 512 cover23p90 cover23p91 cover23p92 cover23d93

private theorem cover23d85 : Certified face23.2 face23.1 (-5) 1 256 :=
  merge (-5) 1 256 cover23p86 cover23p87 cover23p88 cover23d89

private theorem cover23p99 : Certified face23.2 face23.1 (-11) 5 512 :=
  ⟨(.split (.box (-23) 9 1024) (.box (-23) 11 1024) (.split (.box (-43) 17 2048) (.box (-43) 19 2048) (.box (-41) 17 2048) (.box (-41) 19 2048)) (.box (-21) 11 1024)),by decide +kernel⟩

private theorem cover23p100 : Certified face23.2 face23.1 (-11) 7 512 :=
  ⟨(.split (.box (-23) 13 1024) (.box (-23) 15 1024) (.box (-21) 13 1024) (.box (-21) 15 1024)),by decide +kernel⟩

private theorem cover23p102 : Certified face23.2 face23.1 (-19) 9 1024 :=
  ⟨(.split (.box (-39) 17 2048) (.box (-39) 19 2048) (.split (.box (-75) 33 4096) (.box (-75) 35 4096) (.box (-73) 33 4096) (.box (-73) 35 4096)) (.box (-37) 19 2048)),by decide +kernel⟩

private theorem cover23p103 : Certified face23.2 face23.1 (-19) 11 1024 :=
  ⟨(.box (-19) 11 1024),by decide +kernel⟩

private theorem cover23p104 : Certified face23.2 face23.1 (-17) 9 1024 :=
  ⟨(.split (.split (.split (.box (-143) 65 8192) (.box (-143) 67 8192) (.box (-141) 65 8192) (.box (-141) 67 8192)) (.box (-71) 35 4096) (.split (.split (.box (-279) 129 16384) (.box (-279) 131 16384) (.box (-277) 129 16384) (.box (-277) 131 16384)) (.box (-139) 67 8192) (.split (.box (-275) 129 16384) (.box (-275) 131 16384) (.box (-273) 129 16384) (.box (-273) 131 16384)) (.box (-137) 67 8192)) (.box (-69) 35 4096)) (.box (-35) 19 2048) (.split (.split (.box (-135) 65 8192) (.box (-135) 67 8192) (.box (-133) 65 8192) (.box (-133) 67 8192)) (.box (-67) 35 4096) (.box (-65) 33 4096) (.box (-65) 35 4096)) (.box (-33) 19 2048)),by decide +kernel⟩

private theorem cover23p105 : Certified face23.2 face23.1 (-17) 11 1024 :=
  ⟨(.box (-17) 11 1024),by decide +kernel⟩

private theorem cover23d101 : Certified face23.2 face23.1 (-9) 5 512 :=
  merge (-9) 5 512 cover23p102 cover23p103 cover23p104 cover23p105

private theorem cover23p106 : Certified face23.2 face23.1 (-9) 7 512 :=
  ⟨(.split (.box (-19) 13 1024) (.box (-19) 15 1024) (.box (-17) 13 1024) (.box (-17) 15 1024)),by decide +kernel⟩

private theorem cover23d98 : Certified face23.2 face23.1 (-5) 3 256 :=
  merge (-5) 3 256 cover23p99 cover23p100 cover23d101 cover23p106

private theorem cover23d82 : Certified face23.2 face23.1 (-3) 1 128 :=
  merge (-3) 1 128 cover23p83 cover23p84 cover23d85 cover23d98

private theorem cover23p107 : Certified face23.2 face23.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.box (-7) 7 256) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover23p109 : Certified face23.2 face23.1 (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.split (.box (-15) 5 1024) (.split (.box (-31) 13 2048) (.box (-31) 15 2048) (.box (-29) 13 2048) (.box (-29) 15 2048)) (.box (-13) 5 1024) (.box (-13) 7 1024)) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover23p110 : Certified face23.2 face23.1 (-3) 3 256 :=
  ⟨(.split (.split (.split (.box (-31) 17 2048) (.box (-31) 19 2048) (.box (-29) 17 2048) (.box (-29) 19 2048)) (.box (-15) 11 1024) (.box (-13) 9 1024) (.box (-13) 11 1024)) (.split (.box (-15) 13 1024) (.box (-15) 15 1024) (.box (-13) 13 1024) (.box (-13) 15 1024)) (.split (.box (-11) 9 1024) (.box (-11) 11 1024) (.box (-9) 9 1024) (.box (-9) 11 1024)) (.box (-5) 7 512)),by decide +kernel⟩

private theorem cover23p112 : Certified face23.2 face23.1 (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem cover23p113 : Certified face23.2 face23.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover23p115 : Certified face23.2 face23.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.split (.box (-19) 1 8192) (.box (-19) 3 8192) (.box (-17) 1 8192) (.box (-17) 3 8192)) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem cover23p116 : Certified face23.2 face23.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover23p118 : Certified face23.2 face23.1 (-3) 1 2048 :=
  ⟨(.split (.split (.box (-15) 1 8192) (.box (-15) 3 8192) (.box (-13) 1 8192) (.box (-13) 3 8192)) (.split (.box (-15) 5 8192) (.box (-15) 7 8192) (.box (-13) 5 8192) (.box (-13) 7 8192)) (.box (-5) 1 4096) (.split (.box (-11) 5 8192) (.box (-11) 7 8192) (.box (-9) 5 8192) (.box (-9) 7 8192))),by decide +kernel⟩

private theorem cover23p119 : Certified face23.2 face23.1 (-3) 3 2048 :=
  ⟨(.split (.split (.box (-15) 9 8192) (.box (-15) 11 8192) (.box (-13) 9 8192) (.box (-13) 11 8192)) (.box (-7) 7 4096) (.split (.box (-11) 9 8192) (.box (-11) 11 8192) (.box (-9) 9 8192) (.box (-9) 11 8192)) (.split (.box (-11) 13 8192) (.box (-11) 15 8192) (.box (-9) 13 8192) (.box (-9) 15 8192))),by decide +kernel⟩

private theorem cover23p120 : Certified face23.2 face23.1 (-1) 1 2048 :=
  ⟨(.split (.box (-3) 1 4096) (.box (-3) 3 4096) (.box (-1) 1 4096) (.box (-1) 3 4096)),by decide +kernel⟩

private theorem cover23p121 : Certified face23.2 face23.1 (-1) 3 2048 :=
  ⟨(.split (.box (-3) 5 4096) (.split (.box (-7) 13 8192) (.box (-7) 15 8192) (.box (-5) 13 8192) (.box (-5) 15 8192)) (.box (-1) 5 4096) (.box (-1) 7 4096)),by decide +kernel⟩

private theorem cover23d117 : Certified face23.2 face23.1 (-1) 1 1024 :=
  merge (-1) 1 1024 cover23p118 cover23p119 cover23p120 cover23p121

private theorem cover23p122 : Certified face23.2 face23.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.box (-3) 7 2048) (.split (.split (.box (-7) 17 8192) (.box (-7) 19 8192) (.box (-5) 17 8192) (.box (-5) 19 8192)) (.split (.box (-7) 21 8192) (.box (-7) 23 8192) (.box (-5) 21 8192) (.box (-5) 23 8192)) (.box (-1) 9 4096) (.split (.box (-3) 21 8192) (.box (-3) 23 8192) (.box (-1) 21 8192) (.box (-1) 23 8192))) (.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.split (.box (-3) 25 8192) (.box (-3) 27 8192) (.box (-1) 25 8192) (.box (-1) 27 8192)) (.split (.box (-3) 29 8192) (.box (-3) 31 8192) (.box (-1) 29 8192) (.box (-1) 31 8192)))),by decide +kernel⟩

private theorem cover23d114 : Certified face23.2 face23.1 (-1) 1 512 :=
  merge (-1) 1 512 cover23p115 cover23p116 cover23d117 cover23p122

private theorem cover23p123 : Certified face23.2 face23.1 (-1) 3 512 :=
  ⟨(.split (.box (-3) 5 1024) (.box (-3) 7 1024) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.split (.box (-3) 21 4096) (.box (-3) 23 4096) (.box (-1) 21 4096) (.box (-1) 23 4096))) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover23d111 : Certified face23.2 face23.1 (-1) 1 256 :=
  merge (-1) 1 256 cover23p112 cover23p113 cover23d114 cover23p123

private theorem cover23p124 : Certified face23.2 face23.1 (-1) 3 256 :=
  ⟨(.split (.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)) (.box (-3) 7 512) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover23d108 : Certified face23.2 face23.1 (-1) 1 128 :=
  merge (-1) 1 128 cover23p109 cover23p110 cover23d111 cover23p124

private theorem cover23p126 : Certified face23.2 face23.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover23p127 : Certified face23.2 face23.1 (-3) 7 256 :=
  ⟨(.box (-3) 7 256),by decide +kernel⟩

private theorem cover23p128 : Certified face23.2 face23.1 (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.split (.box (-3) 37 2048) (.box (-3) 39 2048) (.box (-1) 37 2048) (.box (-1) 39 2048))) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover23p129 : Certified face23.2 face23.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover23d125 : Certified face23.2 face23.1 (-1) 3 128 :=
  merge (-1) 3 128 cover23p126 cover23p127 cover23p128 cover23p129

private theorem cover23d81 : Certified face23.2 face23.1 (-1) 1 64 :=
  merge (-1) 1 64 cover23d82 cover23p107 cover23d108 cover23d125

private theorem cover23p130 : Certified face23.2 face23.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover23d74 : Certified face23.2 face23.1 (-1) 1 32 :=
  merge (-1) 1 32 cover23d75 cover23p80 cover23d81 cover23p130

private theorem cover23p131 : Certified face23.2 face23.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover23d71 : Certified face23.2 face23.1 (-1) 1 16 :=
  merge (-1) 1 16 cover23p72 cover23p73 cover23d74 cover23p131

private theorem cover23p132 : Certified face23.2 face23.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover23d68 : Certified face23.2 face23.1 (-1) 1 8 :=
  merge (-1) 1 8 cover23p69 cover23p70 cover23d71 cover23p132

private theorem cover23p133 : Certified face23.2 face23.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover23d65 : Certified face23.2 face23.1 (-1) 1 4 :=
  merge (-1) 1 4 cover23p66 cover23p67 cover23d68 cover23p133

private theorem cover23p134 : Certified face23.2 face23.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover23d62 : Certified face23.2 face23.1 (-1) 1 2 :=
  merge (-1) 1 2 cover23p63 cover23p64 cover23d65 cover23p134

private theorem cover23p136 : Certified face23.2 face23.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover23p138 : Certified face23.2 face23.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover23p140 : Certified face23.2 face23.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover23p142 : Certified face23.2 face23.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover23p143 : Certified face23.2 face23.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover23p144 : Certified face23.2 face23.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover23p145 : Certified face23.2 face23.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover23d141 : Certified face23.2 face23.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover23p142 cover23p143 cover23p144 cover23p145

private theorem cover23p146 : Certified face23.2 face23.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover23p147 : Certified face23.2 face23.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover23d139 : Certified face23.2 face23.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover23p140 cover23d141 cover23p146 cover23p147

private theorem cover23p148 : Certified face23.2 face23.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover23p149 : Certified face23.2 face23.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover23d137 : Certified face23.2 face23.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover23p138 cover23d139 cover23p148 cover23p149

private theorem cover23p150 : Certified face23.2 face23.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover23p151 : Certified face23.2 face23.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover23d135 : Certified face23.2 face23.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover23p136 cover23d137 cover23p150 cover23p151

private theorem cover23p160 : Certified face23.2 face23.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)) (.split (.box 1 13 4096) (.box 1 15 4096) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover23p162 : Certified face23.2 face23.1 1 5 1024 :=
  ⟨(.split (.split (.split (.box 1 33 8192) (.box 1 35 8192) (.box 3 33 8192) (.box 3 35 8192)) (.split (.box 1 37 8192) (.box 1 39 8192) (.box 3 37 8192) (.box 3 39 8192)) (.box 3 17 4096) (.box 3 19 4096)) (.split (.box 1 21 4096) (.box 1 23 4096) (.box 3 21 4096) (.box 3 23 4096)) (.split (.box 5 17 4096) (.box 5 19 4096) (.box 7 17 4096) (.box 7 19 4096)) (.split (.box 5 21 4096) (.box 5 23 4096) (.box 7 21 4096) (.box 7 23 4096))),by decide +kernel⟩

private theorem cover23p163 : Certified face23.2 face23.1 1 7 1024 :=
  ⟨(.split (.split (.box 1 25 4096) (.box 1 27 4096) (.box 3 25 4096) (.box 3 27 4096)) (.split (.box 1 29 4096) (.box 1 31 4096) (.box 3 29 4096) (.box 3 31 4096)) (.split (.box 5 25 4096) (.box 5 27 4096) (.box 7 25 4096) (.box 7 27 4096)) (.split (.box 5 29 4096) (.box 5 31 4096) (.box 7 29 4096) (.box 7 31 4096))),by decide +kernel⟩

private theorem cover23p164 : Certified face23.2 face23.1 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem cover23p165 : Certified face23.2 face23.1 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem cover23d161 : Certified face23.2 face23.1 1 3 512 :=
  merge 1 3 512 cover23p162 cover23p163 cover23p164 cover23p165

private theorem cover23p166 : Certified face23.2 face23.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover23p167 : Certified face23.2 face23.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover23d159 : Certified face23.2 face23.1 1 1 256 :=
  merge 1 1 256 cover23p160 cover23d161 cover23p166 cover23p167

private theorem cover23p169 : Certified face23.2 face23.1 1 5 512 :=
  ⟨(.split (.split (.split (.box 1 33 4096) (.box 1 35 4096) (.box 3 33 4096) (.box 3 35 4096)) (.box 1 19 2048) (.split (.box 5 33 4096) (.box 5 35 4096) (.box 7 33 4096) (.box 7 35 4096)) (.split (.box 5 37 4096) (.box 5 39 4096) (.box 7 37 4096) (.box 7 39 4096))) (.split (.box 1 21 2048) (.box 1 23 2048) (.split (.box 5 41 4096) (.box 5 43 4096) (.box 7 41 4096) (.box 7 43 4096)) (.split (.box 5 45 4096) (.box 5 47 4096) (.box 7 45 4096) (.box 7 47 4096))) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover23p170 : Certified face23.2 face23.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.split (.box 5 49 4096) (.box 5 51 4096) (.box 7 49 4096) (.box 7 51 4096)) (.split (.box 5 53 4096) (.box 5 55 4096) (.box 7 53 4096) (.box 7 55 4096))) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover23p171 : Certified face23.2 face23.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover23p172 : Certified face23.2 face23.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover23d168 : Certified face23.2 face23.1 1 3 256 :=
  merge 1 3 256 cover23p169 cover23p170 cover23p171 cover23p172

private theorem cover23p173 : Certified face23.2 face23.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover23p174 : Certified face23.2 face23.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover23d158 : Certified face23.2 face23.1 1 1 128 :=
  merge 1 1 128 cover23d159 cover23d168 cover23p173 cover23p174

private theorem cover23p177 : Certified face23.2 face23.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover23p178 : Certified face23.2 face23.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover23p179 : Certified face23.2 face23.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover23p180 : Certified face23.2 face23.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.split (.box 9 45 2048) (.box 9 47 2048) (.box 11 45 2048) (.box 11 47 2048)) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover23d176 : Certified face23.2 face23.1 1 5 256 :=
  merge 1 5 256 cover23p177 cover23p178 cover23p179 cover23p180

private theorem cover23p182 : Certified face23.2 face23.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover23p183 : Certified face23.2 face23.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover23p184 : Certified face23.2 face23.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover23p185 : Certified face23.2 face23.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover23d181 : Certified face23.2 face23.1 1 7 256 :=
  merge 1 7 256 cover23p182 cover23p183 cover23p184 cover23p185

private theorem cover23p186 : Certified face23.2 face23.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover23p187 : Certified face23.2 face23.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover23d175 : Certified face23.2 face23.1 1 3 128 :=
  merge 1 3 128 cover23d176 cover23d181 cover23p186 cover23p187

private theorem cover23p188 : Certified face23.2 face23.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover23p189 : Certified face23.2 face23.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover23d157 : Certified face23.2 face23.1 1 1 64 :=
  merge 1 1 64 cover23d158 cover23d175 cover23p188 cover23p189

private theorem cover23p190 : Certified face23.2 face23.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover23p191 : Certified face23.2 face23.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover23p192 : Certified face23.2 face23.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover23d156 : Certified face23.2 face23.1 1 1 32 :=
  merge 1 1 32 cover23d157 cover23p190 cover23p191 cover23p192

private theorem cover23p193 : Certified face23.2 face23.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover23p194 : Certified face23.2 face23.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover23p195 : Certified face23.2 face23.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover23d155 : Certified face23.2 face23.1 1 1 16 :=
  merge 1 1 16 cover23d156 cover23p193 cover23p194 cover23p195

private theorem cover23p196 : Certified face23.2 face23.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover23p197 : Certified face23.2 face23.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover23p198 : Certified face23.2 face23.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover23d154 : Certified face23.2 face23.1 1 1 8 :=
  merge 1 1 8 cover23d155 cover23p196 cover23p197 cover23p198

private theorem cover23p199 : Certified face23.2 face23.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover23p200 : Certified face23.2 face23.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover23p201 : Certified face23.2 face23.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover23d153 : Certified face23.2 face23.1 1 1 4 :=
  merge 1 1 4 cover23d154 cover23p199 cover23p200 cover23p201

private theorem cover23p202 : Certified face23.2 face23.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover23p203 : Certified face23.2 face23.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover23p204 : Certified face23.2 face23.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover23d152 : Certified face23.2 face23.1 1 1 2 :=
  merge 1 1 2 cover23d153 cover23p202 cover23p203 cover23p204

private theorem cover23d0 : Certified face23.2 face23.1 0 0 1 :=
  merge 0 0 1 cover23d1 cover23d62 cover23d135 cover23d152

theorem cover23 : Certified face23.2 face23.1 0 0 1 := cover23d0

end Page.Affine.Box
