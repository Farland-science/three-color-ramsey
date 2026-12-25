module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover00p2 : Certified face00.2 face00.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover00p3 : Certified face00.2 face00.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover00p4 : Certified face00.2 face00.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover00p6 : Certified face00.2 face00.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover00p7 : Certified face00.2 face00.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.split (.box (-19) (-3) 64) (.box (-19) (-1) 64) (.box (-17) (-3) 64) (.box (-17) (-1) 64)))),by decide +kernel⟩

private theorem cover00p8 : Certified face00.2 face00.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.box (-7) (-9) 32) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover00p10 : Certified face00.2 face00.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover00p12 : Certified face00.2 face00.1 (-7) (-3) 32 :=
  ⟨(.split (.split (.box (-31) (-15) 128) (.box (-31) (-13) 128) (.box (-29) (-15) 128) (.box (-29) (-13) 128)) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.split (.box (-27) (-15) 128) (.box (-27) (-13) 128) (.box (-25) (-15) 128) (.box (-25) (-13) 128)) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover00p13 : Certified face00.2 face00.1 (-7) (-1) 32 :=
  ⟨(.split (.split (.box (-31) (-7) 128) (.box (-31) (-5) 128) (.box (-29) (-7) 128) (.box (-29) (-5) 128)) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover00p14 : Certified face00.2 face00.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover00p15 : Certified face00.2 face00.1 (-5) (-1) 32 :=
  ⟨(.split (.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)) (.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)) (.split (.split (.box (-39) (-15) 256) (.box (-39) (-13) 256) (.box (-37) (-15) 256) (.box (-37) (-13) 256)) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.split (.box (-35) (-15) 256) (.box (-35) (-13) 256) (.box (-33) (-15) 256) (.box (-33) (-13) 256)) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))) (.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128))),by decide +kernel⟩

private theorem cover00d11 : Certified face00.2 face00.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover00p12 cover00p13 cover00p14 cover00p15

private theorem cover00p16 : Certified face00.2 face00.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.box (-7) (-9) 64) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover00p18 : Certified face00.2 face00.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover00p20 : Certified face00.2 face00.1 (-7) (-3) 64 :=
  ⟨(.split (.split (.box (-31) (-15) 256) (.box (-31) (-13) 256) (.box (-29) (-15) 256) (.box (-29) (-13) 256)) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover00p21 : Certified face00.2 face00.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover00p22 : Certified face00.2 face00.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.split (.box (-47) (-19) 512) (.box (-47) (-17) 512) (.box (-45) (-19) 512) (.box (-45) (-17) 512)) (.box (-21) (-11) 256) (.split (.box (-43) (-19) 512) (.box (-43) (-17) 512) (.box (-41) (-19) 512) (.box (-41) (-17) 512))) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.split (.box (-39) (-19) 512) (.box (-39) (-17) 512) (.box (-37) (-19) 512) (.box (-37) (-17) 512)) (.box (-17) (-11) 256) (.split (.box (-35) (-19) 512) (.box (-35) (-17) 512) (.box (-33) (-19) 512) (.box (-33) (-17) 512)))),by decide +kernel⟩

private theorem cover00p23 : Certified face00.2 face00.1 (-5) (-1) 64 :=
  ⟨(.split (.split (.box (-23) (-7) 256) (.box (-23) (-5) 256) (.split (.box (-43) (-15) 512) (.box (-43) (-13) 512) (.box (-41) (-15) 512) (.box (-41) (-13) 512)) (.box (-21) (-5) 256)) (.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)) (.split (.split (.box (-39) (-15) 512) (.box (-39) (-13) 512) (.box (-37) (-15) 512) (.box (-37) (-13) 512)) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.split (.box (-35) (-15) 512) (.box (-35) (-13) 512) (.box (-33) (-15) 512) (.box (-33) (-13) 512)) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))) (.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.box (-17) (-3) 256) (.box (-17) (-1) 256))),by decide +kernel⟩

private theorem cover00d19 : Certified face00.2 face00.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover00p20 cover00p21 cover00p22 cover00p23

private theorem cover00p24 : Certified face00.2 face00.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.box (-7) (-9) 128) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover00p26 : Certified face00.2 face00.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover00p28 : Certified face00.2 face00.1 (-7) (-3) 128 :=
  ⟨(.split (.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)) (.split (.split (.box (-55) (-23) 1024) (.box (-55) (-21) 1024) (.box (-53) (-23) 1024) (.box (-53) (-21) 1024)) (.box (-27) (-9) 512) (.split (.box (-51) (-23) 1024) (.box (-51) (-21) 1024) (.box (-49) (-23) 1024) (.box (-49) (-21) 1024)) (.split (.box (-51) (-19) 1024) (.box (-51) (-17) 1024) (.box (-49) (-19) 1024) (.box (-49) (-17) 1024)))),by decide +kernel⟩

private theorem cover00p29 : Certified face00.2 face00.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.box (-15) (-1) 256) (.split (.box (-27) (-7) 512) (.box (-27) (-5) 512) (.box (-25) (-7) 512) (.box (-25) (-5) 512)) (.split (.box (-27) (-3) 512) (.box (-27) (-1) 512) (.box (-25) (-3) 512) (.box (-25) (-1) 512))),by decide +kernel⟩

private theorem cover00p31 : Certified face00.2 face00.1 (-11) (-7) 256 :=
  ⟨(.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)),by decide +kernel⟩

private theorem cover00p32 : Certified face00.2 face00.1 (-11) (-5) 256 :=
  ⟨(.split (.split (.box (-47) (-23) 1024) (.box (-47) (-21) 1024) (.box (-45) (-23) 1024) (.box (-45) (-21) 1024)) (.split (.box (-47) (-19) 1024) (.box (-47) (-17) 1024) (.box (-45) (-19) 1024) (.box (-45) (-17) 1024)) (.split (.box (-43) (-23) 1024) (.box (-43) (-21) 1024) (.box (-41) (-23) 1024) (.box (-41) (-21) 1024)) (.split (.box (-43) (-19) 1024) (.box (-43) (-17) 1024) (.box (-41) (-19) 1024) (.box (-41) (-17) 1024))),by decide +kernel⟩

private theorem cover00p33 : Certified face00.2 face00.1 (-9) (-7) 256 :=
  ⟨(.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)),by decide +kernel⟩

private theorem cover00p34 : Certified face00.2 face00.1 (-9) (-5) 256 :=
  ⟨(.split (.box (-19) (-11) 512) (.split (.box (-39) (-19) 1024) (.box (-39) (-17) 1024) (.box (-37) (-19) 1024) (.box (-37) (-17) 1024)) (.box (-17) (-11) 512) (.split (.box (-35) (-19) 1024) (.box (-35) (-17) 1024) (.box (-33) (-19) 1024) (.box (-33) (-17) 1024))),by decide +kernel⟩

private theorem cover00d30 : Certified face00.2 face00.1 (-5) (-3) 128 :=
  merge (-5) (-3) 128 cover00p31 cover00p32 cover00p33 cover00p34

private theorem cover00p35 : Certified face00.2 face00.1 (-5) (-1) 128 :=
  ⟨(.split (.split (.box (-23) (-7) 512) (.box (-23) (-5) 512) (.split (.box (-43) (-15) 1024) (.box (-43) (-13) 1024) (.box (-41) (-15) 1024) (.box (-41) (-13) 1024)) (.box (-21) (-5) 512)) (.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)) (.split (.split (.box (-39) (-15) 1024) (.box (-39) (-13) 1024) (.box (-37) (-15) 1024) (.box (-37) (-13) 1024)) (.box (-19) (-5) 512) (.split (.box (-35) (-15) 1024) (.box (-35) (-13) 1024) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)) (.box (-17) (-5) 512)) (.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512))),by decide +kernel⟩

private theorem cover00d27 : Certified face00.2 face00.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover00p28 cover00p29 cover00d30 cover00p35

private theorem cover00p36 : Certified face00.2 face00.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover00p38 : Certified face00.2 face00.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.split (.box (-31) (-19) 1024) (.box (-31) (-17) 1024) (.box (-29) (-19) 1024) (.box (-29) (-17) 1024)) (.box (-13) (-11) 512) (.split (.box (-27) (-19) 1024) (.box (-27) (-17) 1024) (.box (-25) (-19) 1024) (.box (-25) (-17) 1024))) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover00p40 : Certified face00.2 face00.1 (-7) (-3) 256 :=
  ⟨(.split (.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.split (.box (-51) (-27) 2048) (.box (-51) (-25) 2048) (.box (-49) (-27) 2048) (.box (-49) (-25) 2048))) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.box (-25) (-11) 1024) (.box (-25) (-9) 1024))),by decide +kernel⟩

private theorem cover00p41 : Certified face00.2 face00.1 (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.box (-13) (-3) 512) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover00p43 : Certified face00.2 face00.1 (-11) (-7) 512 :=
  ⟨(.split (.box (-23) (-15) 1024) (.split (.box (-47) (-27) 2048) (.box (-47) (-25) 2048) (.box (-45) (-27) 2048) (.box (-45) (-25) 2048)) (.box (-21) (-15) 1024) (.split (.box (-43) (-27) 2048) (.box (-43) (-25) 2048) (.box (-41) (-27) 2048) (.box (-41) (-25) 2048))),by decide +kernel⟩

private theorem cover00p44 : Certified face00.2 face00.1 (-11) (-5) 512 :=
  ⟨(.split (.box (-23) (-11) 1024) (.box (-23) (-9) 1024) (.split (.box (-43) (-23) 2048) (.box (-43) (-21) 2048) (.box (-41) (-23) 2048) (.box (-41) (-21) 2048)) (.box (-21) (-9) 1024)),by decide +kernel⟩

private theorem cover00p45 : Certified face00.2 face00.1 (-9) (-7) 512 :=
  ⟨(.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)),by decide +kernel⟩

private theorem cover00p46 : Certified face00.2 face00.1 (-9) (-5) 512 :=
  ⟨(.split (.split (.box (-39) (-23) 2048) (.box (-39) (-21) 2048) (.box (-37) (-23) 2048) (.box (-37) (-21) 2048)) (.split (.box (-39) (-19) 2048) (.box (-39) (-17) 2048) (.box (-37) (-19) 2048) (.box (-37) (-17) 2048)) (.split (.box (-35) (-23) 2048) (.box (-35) (-21) 2048) (.box (-33) (-23) 2048) (.box (-33) (-21) 2048)) (.split (.box (-35) (-19) 2048) (.box (-35) (-17) 2048) (.box (-33) (-19) 2048) (.box (-33) (-17) 2048))),by decide +kernel⟩

private theorem cover00d42 : Certified face00.2 face00.1 (-5) (-3) 256 :=
  merge (-5) (-3) 256 cover00p43 cover00p44 cover00p45 cover00p46

private theorem cover00p47 : Certified face00.2 face00.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.split (.box (-35) (-15) 2048) (.box (-35) (-13) 2048) (.box (-33) (-15) 2048) (.box (-33) (-13) 2048)) (.box (-17) (-5) 1024)) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem cover00d39 : Certified face00.2 face00.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover00p40 cover00p41 cover00d42 cover00p47

private theorem cover00p48 : Certified face00.2 face00.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover00p50 : Certified face00.2 face00.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.split (.box (-31) (-23) 2048) (.box (-31) (-21) 2048) (.box (-29) (-23) 2048) (.box (-29) (-21) 2048)) (.split (.box (-31) (-19) 2048) (.box (-31) (-17) 2048) (.box (-29) (-19) 2048) (.box (-29) (-17) 2048)) (.box (-13) (-11) 1024) (.split (.box (-27) (-19) 2048) (.box (-27) (-17) 2048) (.box (-25) (-19) 2048) (.box (-25) (-17) 2048))) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.split (.box (-23) (-19) 2048) (.box (-23) (-17) 2048) (.box (-21) (-19) 2048) (.box (-21) (-17) 2048)) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover00p52 : Certified face00.2 face00.1 (-7) (-3) 512 :=
  ⟨(.split (.split (.box (-31) (-15) 2048) (.box (-31) (-13) 2048) (.box (-29) (-15) 2048) (.box (-29) (-13) 2048)) (.box (-15) (-5) 1024) (.split (.box (-27) (-15) 2048) (.box (-27) (-13) 2048) (.box (-25) (-15) 2048) (.box (-25) (-13) 2048)) (.split (.box (-27) (-11) 2048) (.box (-27) (-9) 2048) (.box (-25) (-11) 2048) (.box (-25) (-9) 2048))),by decide +kernel⟩

private theorem cover00p53 : Certified face00.2 face00.1 (-7) (-1) 512 :=
  ⟨(.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)),by decide +kernel⟩

private theorem cover00p54 : Certified face00.2 face00.1 (-5) (-3) 512 :=
  ⟨(.split (.split (.box (-23) (-15) 2048) (.box (-23) (-13) 2048) (.box (-21) (-15) 2048) (.box (-21) (-13) 2048)) (.split (.box (-23) (-11) 2048) (.box (-23) (-9) 2048) (.box (-21) (-11) 2048) (.box (-21) (-9) 2048)) (.split (.box (-19) (-15) 2048) (.box (-19) (-13) 2048) (.box (-17) (-15) 2048) (.box (-17) (-13) 2048)) (.split (.box (-19) (-11) 2048) (.box (-19) (-9) 2048) (.box (-17) (-11) 2048) (.box (-17) (-9) 2048))),by decide +kernel⟩

private theorem cover00p55 : Certified face00.2 face00.1 (-5) (-1) 512 :=
  ⟨(.split (.split (.box (-23) (-7) 2048) (.box (-23) (-5) 2048) (.box (-21) (-7) 2048) (.box (-21) (-5) 2048)) (.box (-11) (-1) 1024) (.split (.box (-19) (-7) 2048) (.box (-19) (-5) 2048) (.box (-17) (-7) 2048) (.box (-17) (-5) 2048)) (.split (.box (-19) (-3) 2048) (.box (-19) (-1) 2048) (.box (-17) (-3) 2048) (.box (-17) (-1) 2048))),by decide +kernel⟩

private theorem cover00d51 : Certified face00.2 face00.1 (-3) (-1) 256 :=
  merge (-3) (-1) 256 cover00p52 cover00p53 cover00p54 cover00p55

private theorem cover00p56 : Certified face00.2 face00.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover00p58 : Certified face00.2 face00.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.split (.box (-15) (-11) 2048) (.split (.box (-31) (-19) 4096) (.box (-31) (-17) 4096) (.box (-29) (-19) 4096) (.box (-29) (-17) 4096)) (.box (-13) (-11) 2048) (.box (-13) (-9) 2048)) (.split (.box (-11) (-15) 2048) (.box (-11) (-13) 2048) (.box (-9) (-15) 2048) (.box (-9) (-13) 2048)) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover00p60 : Certified face00.2 face00.1 (-7) (-3) 1024 :=
  ⟨(.split (.split (.box (-31) (-15) 4096) (.box (-31) (-13) 4096) (.box (-29) (-15) 4096) (.box (-29) (-13) 4096)) (.box (-15) (-5) 2048) (.split (.box (-27) (-15) 4096) (.box (-27) (-13) 4096) (.box (-25) (-15) 4096) (.box (-25) (-13) 4096)) (.split (.box (-27) (-11) 4096) (.box (-27) (-9) 4096) (.box (-25) (-11) 4096) (.box (-25) (-9) 4096))),by decide +kernel⟩

private theorem cover00p61 : Certified face00.2 face00.1 (-7) (-1) 1024 :=
  ⟨(.split (.box (-15) (-3) 2048) (.box (-15) (-1) 2048) (.box (-13) (-3) 2048) (.box (-13) (-1) 2048)),by decide +kernel⟩

private theorem cover00p62 : Certified face00.2 face00.1 (-5) (-3) 1024 :=
  ⟨(.split (.split (.box (-23) (-15) 4096) (.box (-23) (-13) 4096) (.box (-21) (-15) 4096) (.box (-21) (-13) 4096)) (.split (.box (-23) (-11) 4096) (.box (-23) (-9) 4096) (.box (-21) (-11) 4096) (.split (.box (-43) (-19) 8192) (.box (-43) (-17) 8192) (.box (-41) (-19) 8192) (.box (-41) (-17) 8192))) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.split (.box (-39) (-19) 8192) (.box (-39) (-17) 8192) (.box (-37) (-19) 8192) (.box (-37) (-17) 8192)) (.box (-17) (-11) 4096) (.box (-17) (-9) 4096))),by decide +kernel⟩

private theorem cover00p63 : Certified face00.2 face00.1 (-5) (-1) 1024 :=
  ⟨(.split (.split (.box (-23) (-7) 4096) (.box (-23) (-5) 4096) (.box (-21) (-7) 4096) (.box (-21) (-5) 4096)) (.split (.box (-23) (-3) 4096) (.box (-23) (-1) 4096) (.box (-21) (-3) 4096) (.box (-21) (-1) 4096)) (.split (.split (.box (-39) (-15) 8192) (.box (-39) (-13) 8192) (.box (-37) (-15) 8192) (.box (-37) (-13) 8192)) (.box (-19) (-5) 4096) (.box (-17) (-7) 4096) (.box (-17) (-5) 4096)) (.split (.box (-19) (-3) 4096) (.box (-19) (-1) 4096) (.box (-17) (-3) 4096) (.box (-17) (-1) 4096))),by decide +kernel⟩

private theorem cover00d59 : Certified face00.2 face00.1 (-3) (-1) 512 :=
  merge (-3) (-1) 512 cover00p60 cover00p61 cover00p62 cover00p63

private theorem cover00p64 : Certified face00.2 face00.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover00p66 : Certified face00.2 face00.1 (-3) (-3) 1024 :=
  ⟨(.split (.split (.box (-15) (-15) 4096) (.box (-15) (-13) 4096) (.box (-13) (-15) 4096) (.box (-13) (-13) 4096)) (.box (-7) (-5) 2048) (.split (.box (-11) (-15) 4096) (.box (-11) (-13) 4096) (.box (-9) (-15) 4096) (.box (-9) (-13) 4096)) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover00p67 : Certified face00.2 face00.1 (-3) (-1) 1024 :=
  ⟨(.split (.split (.box (-15) (-7) 4096) (.box (-15) (-5) 4096) (.box (-13) (-7) 4096) (.box (-13) (-5) 4096)) (.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)) (.split (.box (-11) (-7) 4096) (.box (-11) (-5) 4096) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)) (.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.box (-9) (-3) 4096) (.box (-9) (-1) 4096))),by decide +kernel⟩

private theorem cover00p68 : Certified face00.2 face00.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover00p69 : Certified face00.2 face00.1 (-1) (-1) 1024 :=
  ⟨(.split (.split (.box (-7) (-7) 4096) (.box (-7) (-5) 4096) (.box (-5) (-7) 4096) (.box (-5) (-5) 4096)) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover00d65 : Certified face00.2 face00.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover00p66 cover00p67 cover00p68 cover00p69

private theorem cover00d57 : Certified face00.2 face00.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover00p58 cover00d59 cover00p64 cover00d65

private theorem cover00d49 : Certified face00.2 face00.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover00p50 cover00d51 cover00p56 cover00d57

private theorem cover00d37 : Certified face00.2 face00.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover00p38 cover00d39 cover00p48 cover00d49

private theorem cover00d25 : Certified face00.2 face00.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover00p26 cover00d27 cover00p36 cover00d37

private theorem cover00d17 : Certified face00.2 face00.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover00p18 cover00d19 cover00p24 cover00d25

private theorem cover00d9 : Certified face00.2 face00.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover00p10 cover00d11 cover00p16 cover00d17

private theorem cover00d5 : Certified face00.2 face00.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover00p6 cover00p7 cover00p8 cover00d9

private theorem cover00d1 : Certified face00.2 face00.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover00p2 cover00p3 cover00p4 cover00d5

private theorem cover00p71 : Certified face00.2 face00.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover00p72 : Certified face00.2 face00.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover00p74 : Certified face00.2 face00.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.split (.box (-19) 1 64) (.box (-19) 3 64) (.box (-17) 1 64) (.box (-17) 3 64)) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover00p75 : Certified face00.2 face00.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover00p77 : Certified face00.2 face00.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.split (.box (-27) 1 128) (.box (-27) 3 128) (.box (-25) 1 128) (.box (-25) 3 128)) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover00p78 : Certified face00.2 face00.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover00p80 : Certified face00.2 face00.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.split (.box (-27) 1 256) (.box (-27) 3 256) (.box (-25) 1 256) (.box (-25) 3 256)) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.split (.box (-11) 5 128) (.box (-11) 7 128) (.box (-9) 5 128) (.box (-9) 7 128))),by decide +kernel⟩

private theorem cover00p81 : Certified face00.2 face00.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover00p83 : Certified face00.2 face00.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)) (.split (.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)) (.box (-11) 3 256) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.box (-17) 3 512)) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))) (.split (.box (-11) 5 256) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.split (.box (-19) 13 512) (.box (-19) 15 512) (.box (-17) 13 512) (.box (-17) 15 512)))),by decide +kernel⟩

private theorem cover00p84 : Certified face00.2 face00.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.split (.box (-11) 9 256) (.box (-11) 11 256) (.box (-9) 9 256) (.box (-9) 11 256)) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover00p86 : Certified face00.2 face00.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.split (.box (-15) 5 512) (.box (-15) 7 512) (.box (-13) 5 512) (.box (-13) 7 512)) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512))),by decide +kernel⟩

private theorem cover00p87 : Certified face00.2 face00.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover00p89 : Certified face00.2 face00.1 (-3) 1 256 :=
  ⟨(.split (.split (.box (-15) 1 1024) (.box (-15) 3 1024) (.box (-13) 1 1024) (.box (-13) 3 1024)) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover00p90 : Certified face00.2 face00.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem cover00p92 : Certified face00.2 face00.1 (-3) 1 512 :=
  ⟨(.split (.split (.box (-15) 1 2048) (.box (-15) 3 2048) (.box (-13) 1 2048) (.box (-13) 3 2048)) (.box (-7) 3 1024) (.split (.box (-11) 1 2048) (.box (-11) 3 2048) (.split (.box (-19) 1 4096) (.box (-19) 3 4096) (.box (-17) 1 4096) (.box (-17) 3 4096)) (.box (-9) 3 2048)) (.split (.box (-11) 5 2048) (.box (-11) 7 2048) (.box (-9) 5 2048) (.box (-9) 7 2048))),by decide +kernel⟩

private theorem cover00p93 : Certified face00.2 face00.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.split (.box (-11) 9 2048) (.box (-11) 11 2048) (.box (-9) 9 2048) (.box (-9) 11 2048)) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover00p95 : Certified face00.2 face00.1 (-3) 1 1024 :=
  ⟨(.split (.split (.box (-15) 1 4096) (.box (-15) 3 4096) (.box (-13) 1 4096) (.box (-13) 3 4096)) (.split (.box (-15) 5 4096) (.box (-15) 7 4096) (.box (-13) 5 4096) (.box (-13) 7 4096)) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.split (.box (-11) 5 4096) (.box (-11) 7 4096) (.box (-9) 5 4096) (.box (-9) 7 4096))),by decide +kernel⟩

private theorem cover00p96 : Certified face00.2 face00.1 (-3) 3 1024 :=
  ⟨(.split (.split (.box (-15) 9 4096) (.box (-15) 11 4096) (.box (-13) 9 4096) (.box (-13) 11 4096)) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover00p97 : Certified face00.2 face00.1 (-1) 1 1024 :=
  ⟨(.split (.split (.box (-7) 1 4096) (.box (-7) 3 4096) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.box (-3) 3 2048) (.box (-1) 1 2048) (.box (-1) 3 2048)),by decide +kernel⟩

private theorem cover00p98 : Certified face00.2 face00.1 (-1) 3 1024 :=
  ⟨(.split (.box (-3) 5 2048) (.box (-3) 7 2048) (.box (-1) 5 2048) (.box (-1) 7 2048)),by decide +kernel⟩

private theorem cover00d94 : Certified face00.2 face00.1 (-1) 1 512 :=
  merge (-1) 1 512 cover00p95 cover00p96 cover00p97 cover00p98

private theorem cover00p99 : Certified face00.2 face00.1 (-1) 3 512 :=
  ⟨(.split (.split (.box (-7) 9 2048) (.box (-7) 11 2048) (.box (-5) 9 2048) (.box (-5) 11 2048)) (.split (.box (-7) 13 2048) (.box (-7) 15 2048) (.box (-5) 13 2048) (.box (-5) 15 2048)) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.box (-1) 9 2048) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover00d91 : Certified face00.2 face00.1 (-1) 1 256 :=
  merge (-1) 1 256 cover00p92 cover00p93 cover00d94 cover00p99

private theorem cover00p100 : Certified face00.2 face00.1 (-1) 3 256 :=
  ⟨(.split (.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)) (.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover00d88 : Certified face00.2 face00.1 (-1) 1 128 :=
  merge (-1) 1 128 cover00p89 cover00p90 cover00d91 cover00p100

private theorem cover00p101 : Certified face00.2 face00.1 (-1) 3 128 :=
  ⟨(.split (.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)) (.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)) (.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.box (-1) 21 1024) (.box (-1) 23 1024))) (.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024)))),by decide +kernel⟩

private theorem cover00d85 : Certified face00.2 face00.1 (-1) 1 64 :=
  merge (-1) 1 64 cover00p86 cover00p87 cover00d88 cover00p101

private theorem cover00p102 : Certified face00.2 face00.1 (-1) 3 64 :=
  ⟨(.split (.split (.box (-7) 9 256) (.box (-7) 11 256) (.box (-5) 9 256) (.box (-5) 11 256)) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.box (-1) 9 256) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover00d82 : Certified face00.2 face00.1 (-1) 1 32 :=
  merge (-1) 1 32 cover00p83 cover00p84 cover00d85 cover00p102

private theorem cover00p103 : Certified face00.2 face00.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover00d79 : Certified face00.2 face00.1 (-1) 1 16 :=
  merge (-1) 1 16 cover00p80 cover00p81 cover00d82 cover00p103

private theorem cover00p104 : Certified face00.2 face00.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover00d76 : Certified face00.2 face00.1 (-1) 1 8 :=
  merge (-1) 1 8 cover00p77 cover00p78 cover00d79 cover00p104

private theorem cover00p105 : Certified face00.2 face00.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover00d73 : Certified face00.2 face00.1 (-1) 1 4 :=
  merge (-1) 1 4 cover00p74 cover00p75 cover00d76 cover00p105

private theorem cover00p106 : Certified face00.2 face00.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover00d70 : Certified face00.2 face00.1 (-1) 1 2 :=
  merge (-1) 1 2 cover00p71 cover00p72 cover00d73 cover00p106

private theorem cover00p108 : Certified face00.2 face00.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover00p110 : Certified face00.2 face00.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover00p112 : Certified face00.2 face00.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover00p114 : Certified face00.2 face00.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover00p115 : Certified face00.2 face00.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover00p116 : Certified face00.2 face00.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover00p117 : Certified face00.2 face00.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover00d113 : Certified face00.2 face00.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover00p114 cover00p115 cover00p116 cover00p117

private theorem cover00p118 : Certified face00.2 face00.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover00p119 : Certified face00.2 face00.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover00d111 : Certified face00.2 face00.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover00p112 cover00d113 cover00p118 cover00p119

private theorem cover00p120 : Certified face00.2 face00.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover00p121 : Certified face00.2 face00.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover00d109 : Certified face00.2 face00.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover00p110 cover00d111 cover00p120 cover00p121

private theorem cover00p122 : Certified face00.2 face00.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover00p123 : Certified face00.2 face00.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover00d107 : Certified face00.2 face00.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover00p108 cover00d109 cover00p122 cover00p123

private theorem cover00p132 : Certified face00.2 face00.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.box 1 5 2048) (.box 1 7 2048) (.box 3 5 2048) (.box 3 7 2048)) (.box 3 1 1024) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover00p133 : Certified face00.2 face00.1 1 3 512 :=
  ⟨(.split (.split (.box 1 9 2048) (.box 1 11 2048) (.box 3 9 2048) (.box 3 11 2048)) (.split (.box 1 13 2048) (.box 1 15 2048) (.box 3 13 2048) (.box 3 15 2048)) (.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)) (.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048))),by decide +kernel⟩

private theorem cover00p134 : Certified face00.2 face00.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover00p135 : Certified face00.2 face00.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover00d131 : Certified face00.2 face00.1 1 1 256 :=
  merge 1 1 256 cover00p132 cover00p133 cover00p134 cover00p135

private theorem cover00p137 : Certified face00.2 face00.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)) (.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover00p138 : Certified face00.2 face00.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.box 1 15 1024) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover00p139 : Certified face00.2 face00.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover00p140 : Certified face00.2 face00.1 3 7 512 :=
  ⟨(.split (.box 5 13 1024) (.box 5 15 1024) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover00d136 : Certified face00.2 face00.1 1 3 256 :=
  merge 1 3 256 cover00p137 cover00p138 cover00p139 cover00p140

private theorem cover00p141 : Certified face00.2 face00.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.box 5 3 512) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover00p142 : Certified face00.2 face00.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover00d130 : Certified face00.2 face00.1 1 1 128 :=
  merge 1 1 128 cover00d131 cover00d136 cover00p141 cover00p142

private theorem cover00p144 : Certified face00.2 face00.1 1 5 256 :=
  ⟨(.split (.split (.box 1 17 1024) (.box 1 19 1024) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))) (.split (.box 1 21 1024) (.box 1 23 1024) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.box 3 23 1024)) (.split (.box 5 17 1024) (.box 5 19 1024) (.box 7 17 1024) (.box 7 19 1024)) (.split (.box 5 21 1024) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024))),by decide +kernel⟩

private theorem cover00p145 : Certified face00.2 face00.1 1 7 256 :=
  ⟨(.split (.split (.box 1 25 1024) (.box 1 27 1024) (.box 3 25 1024) (.box 3 27 1024)) (.split (.box 1 29 1024) (.box 1 31 1024) (.box 3 29 1024) (.box 3 31 1024)) (.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)) (.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024))),by decide +kernel⟩

private theorem cover00p146 : Certified face00.2 face00.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover00p147 : Certified face00.2 face00.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover00d143 : Certified face00.2 face00.1 1 3 128 :=
  merge 1 3 128 cover00p144 cover00p145 cover00p146 cover00p147

private theorem cover00p148 : Certified face00.2 face00.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover00p149 : Certified face00.2 face00.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover00d129 : Certified face00.2 face00.1 1 1 64 :=
  merge 1 1 64 cover00d130 cover00d143 cover00p148 cover00p149

private theorem cover00p150 : Certified face00.2 face00.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover00p151 : Certified face00.2 face00.1 3 1 64 :=
  ⟨(.split (.box 5 1 128) (.box 5 3 128) (.box 7 1 128) (.box 7 3 128)),by decide +kernel⟩

private theorem cover00p152 : Certified face00.2 face00.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover00d128 : Certified face00.2 face00.1 1 1 32 :=
  merge 1 1 32 cover00d129 cover00p150 cover00p151 cover00p152

private theorem cover00p153 : Certified face00.2 face00.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover00p154 : Certified face00.2 face00.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover00p155 : Certified face00.2 face00.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover00d127 : Certified face00.2 face00.1 1 1 16 :=
  merge 1 1 16 cover00d128 cover00p153 cover00p154 cover00p155

private theorem cover00p156 : Certified face00.2 face00.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover00p157 : Certified face00.2 face00.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover00p158 : Certified face00.2 face00.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover00d126 : Certified face00.2 face00.1 1 1 8 :=
  merge 1 1 8 cover00d127 cover00p156 cover00p157 cover00p158

private theorem cover00p159 : Certified face00.2 face00.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover00p160 : Certified face00.2 face00.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover00p161 : Certified face00.2 face00.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover00d125 : Certified face00.2 face00.1 1 1 4 :=
  merge 1 1 4 cover00d126 cover00p159 cover00p160 cover00p161

private theorem cover00p162 : Certified face00.2 face00.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover00p163 : Certified face00.2 face00.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover00p164 : Certified face00.2 face00.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover00d124 : Certified face00.2 face00.1 1 1 2 :=
  merge 1 1 2 cover00d125 cover00p162 cover00p163 cover00p164

private theorem cover00d0 : Certified face00.2 face00.1 0 0 1 :=
  merge 0 0 1 cover00d1 cover00d70 cover00d107 cover00d124

theorem cover00 : Certified face00.2 face00.1 0 0 1 := cover00d0

end Page.Affine.Box
