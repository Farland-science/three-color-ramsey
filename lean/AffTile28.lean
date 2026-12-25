module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover28p2 : Certified face28.2 face28.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover28p3 : Certified face28.2 face28.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover28p4 : Certified face28.2 face28.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover28p6 : Certified face28.2 face28.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover28p7 : Certified face28.2 face28.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover28p8 : Certified face28.2 face28.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.box (-7) (-9) 32) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover28p10 : Certified face28.2 face28.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover28p12 : Certified face28.2 face28.1 (-7) (-3) 32 :=
  ⟨(.split (.split (.box (-31) (-15) 128) (.box (-31) (-13) 128) (.box (-29) (-15) 128) (.box (-29) (-13) 128)) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.split (.box (-27) (-15) 128) (.box (-27) (-13) 128) (.box (-25) (-15) 128) (.box (-25) (-13) 128)) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.split (.box (-51) (-19) 256) (.box (-51) (-17) 256) (.box (-49) (-19) 256) (.box (-49) (-17) 256)))),by decide +kernel⟩

private theorem cover28p13 : Certified face28.2 face28.1 (-7) (-1) 32 :=
  ⟨(.split (.split (.box (-31) (-7) 128) (.box (-31) (-5) 128) (.box (-29) (-7) 128) (.box (-29) (-5) 128)) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.split (.box (-51) (-15) 256) (.box (-51) (-13) 256) (.box (-49) (-15) 256) (.box (-49) (-13) 256)) (.box (-25) (-5) 128)) (.box (-13) (-1) 64)),by decide +kernel⟩

private theorem cover28p14 : Certified face28.2 face28.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.split (.box (-47) (-19) 256) (.box (-47) (-17) 256) (.box (-45) (-19) 256) (.box (-45) (-17) 256)) (.box (-21) (-11) 128) (.split (.box (-43) (-19) 256) (.box (-43) (-17) 256) (.box (-41) (-19) 256) (.box (-41) (-17) 256))) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.split (.box (-39) (-19) 256) (.box (-39) (-17) 256) (.box (-37) (-19) 256) (.box (-37) (-17) 256)) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover28p16 : Certified face28.2 face28.1 (-11) (-3) 64 :=
  ⟨(.split (.split (.box (-47) (-15) 256) (.box (-47) (-13) 256) (.box (-45) (-15) 256) (.box (-45) (-13) 256)) (.box (-23) (-5) 128) (.split (.box (-43) (-15) 256) (.box (-43) (-13) 256) (.box (-41) (-15) 256) (.box (-41) (-13) 256)) (.box (-21) (-5) 128)),by decide +kernel⟩

private theorem cover28p17 : Certified face28.2 face28.1 (-11) (-1) 64 :=
  ⟨(.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem cover28p18 : Certified face28.2 face28.1 (-9) (-3) 64 :=
  ⟨(.split (.split (.box (-39) (-15) 256) (.box (-39) (-13) 256) (.box (-37) (-15) 256) (.box (-37) (-13) 256)) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.split (.box (-35) (-15) 256) (.box (-35) (-13) 256) (.box (-33) (-15) 256) (.box (-33) (-13) 256)) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))),by decide +kernel⟩

private theorem cover28p19 : Certified face28.2 face28.1 (-9) (-1) 64 :=
  ⟨(.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.box (-17) (-3) 128) (.box (-17) (-1) 128)),by decide +kernel⟩

private theorem cover28d15 : Certified face28.2 face28.1 (-5) (-1) 32 :=
  merge (-5) (-1) 32 cover28p16 cover28p17 cover28p18 cover28p19

private theorem cover28d11 : Certified face28.2 face28.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover28p12 cover28p13 cover28p14 cover28d15

private theorem cover28p20 : Certified face28.2 face28.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.box (-7) (-9) 64) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover28p22 : Certified face28.2 face28.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover28p24 : Certified face28.2 face28.1 (-7) (-3) 64 :=
  ⟨(.split (.split (.box (-31) (-15) 256) (.box (-31) (-13) 256) (.box (-29) (-15) 256) (.box (-29) (-13) 256)) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover28p25 : Certified face28.2 face28.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.box (-13) (-1) 128)),by decide +kernel⟩

private theorem cover28p26 : Certified face28.2 face28.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.split (.box (-47) (-19) 512) (.box (-47) (-17) 512) (.box (-45) (-19) 512) (.box (-45) (-17) 512)) (.box (-21) (-11) 256) (.split (.box (-43) (-19) 512) (.box (-43) (-17) 512) (.box (-41) (-19) 512) (.box (-41) (-17) 512))) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.split (.box (-39) (-19) 512) (.box (-39) (-17) 512) (.box (-37) (-19) 512) (.box (-37) (-17) 512)) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover28p27 : Certified face28.2 face28.1 (-5) (-1) 64 :=
  ⟨(.split (.split (.box (-23) (-7) 256) (.box (-23) (-5) 256) (.split (.box (-43) (-15) 512) (.box (-43) (-13) 512) (.box (-41) (-15) 512) (.box (-41) (-13) 512)) (.box (-21) (-5) 256)) (.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)) (.split (.split (.box (-39) (-15) 512) (.box (-39) (-13) 512) (.box (-37) (-15) 512) (.box (-37) (-13) 512)) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.split (.box (-35) (-15) 512) (.box (-35) (-13) 512) (.box (-33) (-15) 512) (.box (-33) (-13) 512)) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))) (.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.box (-17) (-3) 256) (.box (-17) (-1) 256))),by decide +kernel⟩

private theorem cover28d23 : Certified face28.2 face28.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover28p24 cover28p25 cover28p26 cover28p27

private theorem cover28p28 : Certified face28.2 face28.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover28p30 : Certified face28.2 face28.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover28p32 : Certified face28.2 face28.1 (-7) (-3) 128 :=
  ⟨(.split (.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)) (.split (.box (-27) (-11) 512) (.box (-27) (-9) 512) (.box (-25) (-11) 512) (.box (-25) (-9) 512))),by decide +kernel⟩

private theorem cover28p33 : Certified face28.2 face28.1 (-7) (-1) 128 :=
  ⟨(.split (.box (-15) (-3) 256) (.box (-15) (-1) 256) (.split (.box (-27) (-7) 512) (.box (-27) (-5) 512) (.box (-25) (-7) 512) (.box (-25) (-5) 512)) (.box (-13) (-1) 256)),by decide +kernel⟩

private theorem cover28p34 : Certified face28.2 face28.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.box (-23) (-9) 512) (.box (-21) (-11) 512) (.split (.box (-43) (-19) 1024) (.box (-43) (-17) 1024) (.box (-41) (-19) 1024) (.box (-41) (-17) 1024))) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.split (.box (-39) (-19) 1024) (.box (-39) (-17) 1024) (.box (-37) (-19) 1024) (.box (-37) (-17) 1024)) (.box (-17) (-11) 512) (.split (.box (-35) (-19) 1024) (.box (-35) (-17) 1024) (.box (-33) (-19) 1024) (.box (-33) (-17) 1024)))),by decide +kernel⟩

private theorem cover28p35 : Certified face28.2 face28.1 (-5) (-1) 128 :=
  ⟨(.split (.split (.box (-23) (-7) 512) (.box (-23) (-5) 512) (.split (.box (-43) (-15) 1024) (.box (-43) (-13) 1024) (.box (-41) (-15) 1024) (.box (-41) (-13) 1024)) (.box (-21) (-5) 512)) (.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)) (.split (.split (.box (-39) (-15) 1024) (.box (-39) (-13) 1024) (.box (-37) (-15) 1024) (.box (-37) (-13) 1024)) (.box (-19) (-5) 512) (.split (.box (-35) (-15) 1024) (.box (-35) (-13) 1024) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)) (.split (.box (-35) (-11) 1024) (.box (-35) (-9) 1024) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))) (.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512))),by decide +kernel⟩

private theorem cover28d31 : Certified face28.2 face28.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover28p32 cover28p33 cover28p34 cover28p35

private theorem cover28p36 : Certified face28.2 face28.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover28p38 : Certified face28.2 face28.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.split (.box (-31) (-19) 1024) (.box (-31) (-17) 1024) (.box (-29) (-19) 1024) (.box (-29) (-17) 1024)) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover28p40 : Certified face28.2 face28.1 (-7) (-3) 256 :=
  ⟨(.split (.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.box (-25) (-11) 1024) (.box (-25) (-9) 1024))),by decide +kernel⟩

private theorem cover28p41 : Certified face28.2 face28.1 (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.box (-25) (-7) 1024) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover28p43 : Certified face28.2 face28.1 (-11) (-7) 512 :=
  ⟨(.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)),by decide +kernel⟩

private theorem cover28p44 : Certified face28.2 face28.1 (-11) (-5) 512 :=
  ⟨(.split (.split (.box (-47) (-23) 2048) (.box (-47) (-21) 2048) (.box (-45) (-23) 2048) (.box (-45) (-21) 2048)) (.box (-23) (-9) 1024) (.split (.box (-43) (-23) 2048) (.box (-43) (-21) 2048) (.box (-41) (-23) 2048) (.box (-41) (-21) 2048)) (.split (.box (-43) (-19) 2048) (.box (-43) (-17) 2048) (.box (-41) (-19) 2048) (.box (-41) (-17) 2048))),by decide +kernel⟩

private theorem cover28p45 : Certified face28.2 face28.1 (-9) (-7) 512 :=
  ⟨(.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)),by decide +kernel⟩

private theorem cover28p46 : Certified face28.2 face28.1 (-9) (-5) 512 :=
  ⟨(.split (.split (.box (-39) (-23) 2048) (.box (-39) (-21) 2048) (.box (-37) (-23) 2048) (.box (-37) (-21) 2048)) (.split (.box (-39) (-19) 2048) (.box (-39) (-17) 2048) (.box (-37) (-19) 2048) (.box (-37) (-17) 2048)) (.box (-17) (-11) 1024) (.split (.box (-35) (-19) 2048) (.box (-35) (-17) 2048) (.box (-33) (-19) 2048) (.box (-33) (-17) 2048))),by decide +kernel⟩

private theorem cover28d42 : Certified face28.2 face28.1 (-5) (-3) 256 :=
  merge (-5) (-3) 256 cover28p43 cover28p44 cover28p45 cover28p46

private theorem cover28p47 : Certified face28.2 face28.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.split (.box (-35) (-15) 2048) (.box (-35) (-13) 2048) (.box (-33) (-15) 2048) (.box (-33) (-13) 2048)) (.box (-17) (-5) 1024)) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem cover28d39 : Certified face28.2 face28.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover28p40 cover28p41 cover28d42 cover28p47

private theorem cover28p48 : Certified face28.2 face28.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover28p50 : Certified face28.2 face28.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.split (.box (-31) (-19) 2048) (.box (-31) (-17) 2048) (.box (-29) (-19) 2048) (.box (-29) (-17) 2048)) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover28p52 : Certified face28.2 face28.1 (-7) (-3) 512 :=
  ⟨(.split (.split (.box (-31) (-15) 2048) (.box (-31) (-13) 2048) (.box (-29) (-15) 2048) (.box (-29) (-13) 2048)) (.box (-15) (-5) 1024) (.split (.box (-27) (-15) 2048) (.box (-27) (-13) 2048) (.box (-25) (-15) 2048) (.box (-25) (-13) 2048)) (.split (.box (-27) (-11) 2048) (.box (-27) (-9) 2048) (.box (-25) (-11) 2048) (.box (-25) (-9) 2048))),by decide +kernel⟩

private theorem cover28p53 : Certified face28.2 face28.1 (-7) (-1) 512 :=
  ⟨(.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)),by decide +kernel⟩

private theorem cover28p54 : Certified face28.2 face28.1 (-5) (-3) 512 :=
  ⟨(.split (.split (.box (-23) (-15) 2048) (.box (-23) (-13) 2048) (.box (-21) (-15) 2048) (.box (-21) (-13) 2048)) (.split (.box (-23) (-11) 2048) (.box (-23) (-9) 2048) (.box (-21) (-11) 2048) (.box (-21) (-9) 2048)) (.box (-9) (-7) 1024) (.split (.box (-19) (-11) 2048) (.box (-19) (-9) 2048) (.box (-17) (-11) 2048) (.box (-17) (-9) 2048))),by decide +kernel⟩

private theorem cover28p55 : Certified face28.2 face28.1 (-5) (-1) 512 :=
  ⟨(.split (.split (.box (-23) (-7) 2048) (.box (-23) (-5) 2048) (.box (-21) (-7) 2048) (.box (-21) (-5) 2048)) (.box (-11) (-1) 1024) (.split (.box (-19) (-7) 2048) (.box (-19) (-5) 2048) (.box (-17) (-7) 2048) (.box (-17) (-5) 2048)) (.split (.box (-19) (-3) 2048) (.box (-19) (-1) 2048) (.box (-17) (-3) 2048) (.box (-17) (-1) 2048))),by decide +kernel⟩

private theorem cover28d51 : Certified face28.2 face28.1 (-3) (-1) 256 :=
  merge (-3) (-1) 256 cover28p52 cover28p53 cover28p54 cover28p55

private theorem cover28p56 : Certified face28.2 face28.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover28p58 : Certified face28.2 face28.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.split (.box (-15) (-11) 2048) (.box (-15) (-9) 2048) (.box (-13) (-11) 2048) (.box (-13) (-9) 2048)) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover28p60 : Certified face28.2 face28.1 (-7) (-3) 1024 :=
  ⟨(.split (.box (-15) (-7) 2048) (.box (-15) (-5) 2048) (.split (.box (-27) (-15) 4096) (.box (-27) (-13) 4096) (.box (-25) (-15) 4096) (.box (-25) (-13) 4096)) (.split (.box (-27) (-11) 4096) (.box (-27) (-9) 4096) (.box (-25) (-11) 4096) (.box (-25) (-9) 4096))),by decide +kernel⟩

private theorem cover28p61 : Certified face28.2 face28.1 (-7) (-1) 1024 :=
  ⟨(.split (.box (-15) (-3) 2048) (.box (-15) (-1) 2048) (.split (.box (-27) (-7) 4096) (.box (-27) (-5) 4096) (.box (-25) (-7) 4096) (.box (-25) (-5) 4096)) (.box (-13) (-1) 2048)),by decide +kernel⟩

private theorem cover28p62 : Certified face28.2 face28.1 (-5) (-3) 1024 :=
  ⟨(.split (.split (.box (-23) (-15) 4096) (.box (-23) (-13) 4096) (.box (-21) (-15) 4096) (.box (-21) (-13) 4096)) (.split (.box (-23) (-11) 4096) (.box (-23) (-9) 4096) (.box (-21) (-11) 4096) (.box (-21) (-9) 4096)) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.split (.box (-39) (-19) 8192) (.box (-39) (-17) 8192) (.box (-37) (-19) 8192) (.box (-37) (-17) 8192)) (.box (-17) (-11) 4096) (.split (.box (-35) (-19) 8192) (.box (-35) (-17) 8192) (.box (-33) (-19) 8192) (.box (-33) (-17) 8192)))),by decide +kernel⟩

private theorem cover28p63 : Certified face28.2 face28.1 (-5) (-1) 1024 :=
  ⟨(.split (.split (.box (-23) (-7) 4096) (.box (-23) (-5) 4096) (.box (-21) (-7) 4096) (.box (-21) (-5) 4096)) (.split (.box (-23) (-3) 4096) (.box (-23) (-1) 4096) (.box (-21) (-3) 4096) (.box (-21) (-1) 4096)) (.split (.split (.box (-39) (-15) 8192) (.box (-39) (-13) 8192) (.box (-37) (-15) 8192) (.box (-37) (-13) 8192)) (.box (-19) (-5) 4096) (.split (.box (-35) (-15) 8192) (.box (-35) (-13) 8192) (.box (-33) (-15) 8192) (.box (-33) (-13) 8192)) (.split (.box (-35) (-11) 8192) (.box (-35) (-9) 8192) (.box (-33) (-11) 8192) (.box (-33) (-9) 8192))) (.split (.box (-19) (-3) 4096) (.box (-19) (-1) 4096) (.box (-17) (-3) 4096) (.box (-17) (-1) 4096))),by decide +kernel⟩

private theorem cover28d59 : Certified face28.2 face28.1 (-3) (-1) 512 :=
  merge (-3) (-1) 512 cover28p60 cover28p61 cover28p62 cover28p63

private theorem cover28p64 : Certified face28.2 face28.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover28p66 : Certified face28.2 face28.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.split (.box (-11) (-15) 4096) (.box (-11) (-13) 4096) (.box (-9) (-15) 4096) (.box (-9) (-13) 4096)) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover28p67 : Certified face28.2 face28.1 (-3) (-1) 1024 :=
  ⟨(.split (.split (.split (.box (-31) (-15) 8192) (.box (-31) (-13) 8192) (.box (-29) (-15) 8192) (.box (-29) (-13) 8192)) (.split (.box (-31) (-11) 8192) (.box (-31) (-9) 8192) (.box (-29) (-11) 8192) (.box (-29) (-9) 8192)) (.box (-13) (-7) 4096) (.box (-13) (-5) 4096)) (.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.split (.box (-27) (-7) 8192) (.box (-27) (-5) 8192) (.box (-25) (-7) 8192) (.box (-25) (-5) 8192)) (.box (-13) (-1) 4096)) (.split (.box (-11) (-7) 4096) (.box (-11) (-5) 4096) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)) (.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.box (-9) (-3) 4096) (.box (-9) (-1) 4096))),by decide +kernel⟩

private theorem cover28p68 : Certified face28.2 face28.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover28p69 : Certified face28.2 face28.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover28d65 : Certified face28.2 face28.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover28p66 cover28p67 cover28p68 cover28p69

private theorem cover28d57 : Certified face28.2 face28.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover28p58 cover28d59 cover28p64 cover28d65

private theorem cover28d49 : Certified face28.2 face28.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover28p50 cover28d51 cover28p56 cover28d57

private theorem cover28d37 : Certified face28.2 face28.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover28p38 cover28d39 cover28p48 cover28d49

private theorem cover28d29 : Certified face28.2 face28.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover28p30 cover28d31 cover28p36 cover28d37

private theorem cover28d21 : Certified face28.2 face28.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover28p22 cover28d23 cover28p28 cover28d29

private theorem cover28d9 : Certified face28.2 face28.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover28p10 cover28d11 cover28p20 cover28d21

private theorem cover28d5 : Certified face28.2 face28.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover28p6 cover28p7 cover28p8 cover28d9

private theorem cover28d1 : Certified face28.2 face28.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover28p2 cover28p3 cover28p4 cover28d5

private theorem cover28p71 : Certified face28.2 face28.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover28p72 : Certified face28.2 face28.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover28p74 : Certified face28.2 face28.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.box (-9) 1 32) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover28p75 : Certified face28.2 face28.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover28p77 : Certified face28.2 face28.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.box (-11) 1 64) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover28p78 : Certified face28.2 face28.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover28p80 : Certified face28.2 face28.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.box (-11) 1 128) (.box (-11) 3 128) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover28p81 : Certified face28.2 face28.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover28p83 : Certified face28.2 face28.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)) (.split (.box (-11) 1 256) (.box (-11) 3 256) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.box (-17) 3 512)) (.box (-9) 3 256)) (.split (.box (-11) 5 256) (.split (.box (-23) 13 512) (.box (-23) 15 512) (.box (-21) 13 512) (.box (-21) 15 512)) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.split (.box (-19) 13 512) (.box (-19) 15 512) (.box (-17) 13 512) (.box (-17) 15 512)))),by decide +kernel⟩

private theorem cover28p84 : Certified face28.2 face28.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover28p86 : Certified face28.2 face28.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.split (.box (-15) 5 512) (.box (-15) 7 512) (.box (-13) 5 512) (.box (-13) 7 512)) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512))),by decide +kernel⟩

private theorem cover28p87 : Certified face28.2 face28.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover28p89 : Certified face28.2 face28.1 (-3) 1 256 :=
  ⟨(.split (.split (.box (-15) 1 1024) (.box (-15) 3 1024) (.box (-13) 1 1024) (.box (-13) 3 1024)) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover28p90 : Certified face28.2 face28.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.split (.box (-11) 9 1024) (.box (-11) 11 1024) (.box (-9) 9 1024) (.box (-9) 11 1024)) (.box (-5) 7 512)),by decide +kernel⟩

private theorem cover28p92 : Certified face28.2 face28.1 (-3) 1 512 :=
  ⟨(.split (.split (.box (-15) 1 2048) (.box (-15) 3 2048) (.box (-13) 1 2048) (.box (-13) 3 2048)) (.box (-7) 3 1024) (.split (.box (-11) 1 2048) (.box (-11) 3 2048) (.split (.box (-19) 1 4096) (.box (-19) 3 4096) (.box (-17) 1 4096) (.box (-17) 3 4096)) (.split (.box (-19) 5 4096) (.box (-19) 7 4096) (.box (-17) 5 4096) (.box (-17) 7 4096))) (.split (.box (-11) 5 2048) (.box (-11) 7 2048) (.box (-9) 5 2048) (.box (-9) 7 2048))),by decide +kernel⟩

private theorem cover28p93 : Certified face28.2 face28.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.split (.box (-11) 9 2048) (.box (-11) 11 2048) (.box (-9) 9 2048) (.box (-9) 11 2048)) (.split (.box (-11) 13 2048) (.box (-11) 15 2048) (.box (-9) 13 2048) (.box (-9) 15 2048))),by decide +kernel⟩

private theorem cover28p95 : Certified face28.2 face28.1 (-3) 1 1024 :=
  ⟨(.split (.split (.box (-15) 1 4096) (.box (-15) 3 4096) (.box (-13) 1 4096) (.box (-13) 3 4096)) (.split (.box (-15) 5 4096) (.box (-15) 7 4096) (.box (-13) 5 4096) (.box (-13) 7 4096)) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.split (.box (-11) 5 4096) (.box (-11) 7 4096) (.box (-9) 5 4096) (.box (-9) 7 4096))),by decide +kernel⟩

private theorem cover28p96 : Certified face28.2 face28.1 (-3) 3 1024 :=
  ⟨(.split (.split (.box (-15) 9 4096) (.box (-15) 11 4096) (.box (-13) 9 4096) (.box (-13) 11 4096)) (.split (.box (-15) 13 4096) (.box (-15) 15 4096) (.box (-13) 13 4096) (.box (-13) 15 4096)) (.split (.box (-11) 9 4096) (.box (-11) 11 4096) (.box (-9) 9 4096) (.box (-9) 11 4096)) (.split (.box (-11) 13 4096) (.box (-11) 15 4096) (.box (-9) 13 4096) (.box (-9) 15 4096))),by decide +kernel⟩

private theorem cover28p97 : Certified face28.2 face28.1 (-1) 1 1024 :=
  ⟨(.split (.split (.box (-7) 1 4096) (.box (-7) 3 4096) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.box (-5) 5 4096) (.box (-5) 7 4096)) (.box (-1) 1 2048) (.box (-1) 3 2048)),by decide +kernel⟩

private theorem cover28p98 : Certified face28.2 face28.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.split (.box (-7) 13 4096) (.box (-7) 15 4096) (.box (-5) 13 4096) (.box (-5) 15 4096)) (.box (-1) 5 2048) (.box (-1) 7 2048)),by decide +kernel⟩

private theorem cover28d94 : Certified face28.2 face28.1 (-1) 1 512 :=
  merge (-1) 1 512 cover28p95 cover28p96 cover28p97 cover28p98

private theorem cover28p99 : Certified face28.2 face28.1 (-1) 3 512 :=
  ⟨(.split (.split (.box (-7) 9 2048) (.box (-7) 11 2048) (.box (-5) 9 2048) (.box (-5) 11 2048)) (.split (.box (-7) 13 2048) (.box (-7) 15 2048) (.box (-5) 13 2048) (.box (-5) 15 2048)) (.split (.split (.box (-7) 17 4096) (.box (-7) 19 4096) (.box (-5) 17 4096) (.box (-5) 19 4096)) (.box (-3) 11 2048) (.box (-1) 9 2048) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover28d91 : Certified face28.2 face28.1 (-1) 1 256 :=
  merge (-1) 1 256 cover28p92 cover28p93 cover28d94 cover28p99

private theorem cover28p100 : Certified face28.2 face28.1 (-1) 3 256 :=
  ⟨(.split (.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)) (.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.split (.box (-3) 21 2048) (.box (-3) 23 2048) (.box (-1) 21 2048) (.box (-1) 23 2048))) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.split (.box (-3) 25 2048) (.box (-3) 27 2048) (.box (-1) 25 2048) (.box (-1) 27 2048)) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover28d88 : Certified face28.2 face28.1 (-1) 1 128 :=
  merge (-1) 1 128 cover28p89 cover28p90 cover28d91 cover28p100

private theorem cover28p101 : Certified face28.2 face28.1 (-1) 3 128 :=
  ⟨(.split (.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)) (.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)) (.split (.split (.box (-7) 17 1024) (.box (-7) 19 1024) (.box (-5) 17 1024) (.box (-5) 19 1024)) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.box (-1) 21 1024) (.box (-1) 23 1024))) (.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024)))),by decide +kernel⟩

private theorem cover28d85 : Certified face28.2 face28.1 (-1) 1 64 :=
  merge (-1) 1 64 cover28p86 cover28p87 cover28d88 cover28p101

private theorem cover28p102 : Certified face28.2 face28.1 (-1) 3 64 :=
  ⟨(.split (.split (.box (-7) 9 256) (.box (-7) 11 256) (.box (-5) 9 256) (.box (-5) 11 256)) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover28d82 : Certified face28.2 face28.1 (-1) 1 32 :=
  merge (-1) 1 32 cover28p83 cover28p84 cover28d85 cover28p102

private theorem cover28p103 : Certified face28.2 face28.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover28d79 : Certified face28.2 face28.1 (-1) 1 16 :=
  merge (-1) 1 16 cover28p80 cover28p81 cover28d82 cover28p103

private theorem cover28p104 : Certified face28.2 face28.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover28d76 : Certified face28.2 face28.1 (-1) 1 8 :=
  merge (-1) 1 8 cover28p77 cover28p78 cover28d79 cover28p104

private theorem cover28p105 : Certified face28.2 face28.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover28d73 : Certified face28.2 face28.1 (-1) 1 4 :=
  merge (-1) 1 4 cover28p74 cover28p75 cover28d76 cover28p105

private theorem cover28p106 : Certified face28.2 face28.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover28d70 : Certified face28.2 face28.1 (-1) 1 2 :=
  merge (-1) 1 2 cover28p71 cover28p72 cover28d73 cover28p106

private theorem cover28p108 : Certified face28.2 face28.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover28p110 : Certified face28.2 face28.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover28p112 : Certified face28.2 face28.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover28p114 : Certified face28.2 face28.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover28p115 : Certified face28.2 face28.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover28p116 : Certified face28.2 face28.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover28p117 : Certified face28.2 face28.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover28d113 : Certified face28.2 face28.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover28p114 cover28p115 cover28p116 cover28p117

private theorem cover28p118 : Certified face28.2 face28.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover28p119 : Certified face28.2 face28.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover28d111 : Certified face28.2 face28.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover28p112 cover28d113 cover28p118 cover28p119

private theorem cover28p120 : Certified face28.2 face28.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover28p121 : Certified face28.2 face28.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover28d109 : Certified face28.2 face28.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover28p110 cover28d111 cover28p120 cover28p121

private theorem cover28p122 : Certified face28.2 face28.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover28p123 : Certified face28.2 face28.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover28d107 : Certified face28.2 face28.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover28p108 cover28d109 cover28p122 cover28p123

private theorem cover28p132 : Certified face28.2 face28.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.box 1 5 2048) (.box 1 7 2048) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover28p133 : Certified face28.2 face28.1 1 3 512 :=
  ⟨(.split (.split (.box 1 9 2048) (.box 1 11 2048) (.box 3 9 2048) (.box 3 11 2048)) (.split (.box 1 13 2048) (.box 1 15 2048) (.box 3 13 2048) (.box 3 15 2048)) (.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)) (.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048))),by decide +kernel⟩

private theorem cover28p134 : Certified face28.2 face28.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover28p135 : Certified face28.2 face28.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover28d131 : Certified face28.2 face28.1 1 1 256 :=
  merge 1 1 256 cover28p132 cover28p133 cover28p134 cover28p135

private theorem cover28p137 : Certified face28.2 face28.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)) (.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover28p138 : Certified face28.2 face28.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover28p139 : Certified face28.2 face28.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover28p140 : Certified face28.2 face28.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover28d136 : Certified face28.2 face28.1 1 3 256 :=
  merge 1 3 256 cover28p137 cover28p138 cover28p139 cover28p140

private theorem cover28p141 : Certified face28.2 face28.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover28p142 : Certified face28.2 face28.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover28d130 : Certified face28.2 face28.1 1 1 128 :=
  merge 1 1 128 cover28d131 cover28d136 cover28p141 cover28p142

private theorem cover28p145 : Certified face28.2 face28.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover28p146 : Certified face28.2 face28.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover28p147 : Certified face28.2 face28.1 3 9 512 :=
  ⟨(.split (.box 5 17 1024) (.box 5 19 1024) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover28p148 : Certified face28.2 face28.1 3 11 512 :=
  ⟨(.split (.box 5 21 1024) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover28d144 : Certified face28.2 face28.1 1 5 256 :=
  merge 1 5 256 cover28p145 cover28p146 cover28p147 cover28p148

private theorem cover28p150 : Certified face28.2 face28.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover28p151 : Certified face28.2 face28.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover28p152 : Certified face28.2 face28.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover28p153 : Certified face28.2 face28.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover28d149 : Certified face28.2 face28.1 1 7 256 :=
  merge 1 7 256 cover28p150 cover28p151 cover28p152 cover28p153

private theorem cover28p154 : Certified face28.2 face28.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover28p155 : Certified face28.2 face28.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover28d143 : Certified face28.2 face28.1 1 3 128 :=
  merge 1 3 128 cover28d144 cover28d149 cover28p154 cover28p155

private theorem cover28p156 : Certified face28.2 face28.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover28p157 : Certified face28.2 face28.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover28d129 : Certified face28.2 face28.1 1 1 64 :=
  merge 1 1 64 cover28d130 cover28d143 cover28p156 cover28p157

private theorem cover28p158 : Certified face28.2 face28.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover28p159 : Certified face28.2 face28.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover28p160 : Certified face28.2 face28.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover28d128 : Certified face28.2 face28.1 1 1 32 :=
  merge 1 1 32 cover28d129 cover28p158 cover28p159 cover28p160

private theorem cover28p161 : Certified face28.2 face28.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover28p162 : Certified face28.2 face28.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover28p163 : Certified face28.2 face28.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover28d127 : Certified face28.2 face28.1 1 1 16 :=
  merge 1 1 16 cover28d128 cover28p161 cover28p162 cover28p163

private theorem cover28p164 : Certified face28.2 face28.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover28p165 : Certified face28.2 face28.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover28p166 : Certified face28.2 face28.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover28d126 : Certified face28.2 face28.1 1 1 8 :=
  merge 1 1 8 cover28d127 cover28p164 cover28p165 cover28p166

private theorem cover28p167 : Certified face28.2 face28.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover28p168 : Certified face28.2 face28.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover28p169 : Certified face28.2 face28.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover28d125 : Certified face28.2 face28.1 1 1 4 :=
  merge 1 1 4 cover28d126 cover28p167 cover28p168 cover28p169

private theorem cover28p170 : Certified face28.2 face28.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover28p171 : Certified face28.2 face28.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover28p172 : Certified face28.2 face28.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover28d124 : Certified face28.2 face28.1 1 1 2 :=
  merge 1 1 2 cover28d125 cover28p170 cover28p171 cover28p172

private theorem cover28d0 : Certified face28.2 face28.1 0 0 1 :=
  merge 0 0 1 cover28d1 cover28d70 cover28d107 cover28d124

theorem cover28 : Certified face28.2 face28.1 0 0 1 := cover28d0

end Page.Affine.Box
