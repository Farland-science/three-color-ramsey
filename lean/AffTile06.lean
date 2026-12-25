module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover06p2 : Certified face06.2 face06.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover06p3 : Certified face06.2 face06.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover06p4 : Certified face06.2 face06.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover06p6 : Certified face06.2 face06.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover06p7 : Certified face06.2 face06.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover06p8 : Certified face06.2 face06.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover06p10 : Certified face06.2 face06.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover06p12 : Certified face06.2 face06.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.box (-15) (-5) 64) (.box (-13) (-7) 64) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover06p13 : Certified face06.2 face06.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.box (-13) (-1) 64)),by decide +kernel⟩

private theorem cover06p14 : Certified face06.2 face06.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover06p15 : Certified face06.2 face06.1 (-5) (-1) 32 :=
  ⟨(.split (.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)) (.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)) (.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))) (.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128))),by decide +kernel⟩

private theorem cover06d11 : Certified face06.2 face06.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover06p12 cover06p13 cover06p14 cover06p15

private theorem cover06p16 : Certified face06.2 face06.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover06p18 : Certified face06.2 face06.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover06p20 : Certified face06.2 face06.1 (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover06p21 : Certified face06.2 face06.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover06p22 : Certified face06.2 face06.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover06p23 : Certified face06.2 face06.1 (-5) (-1) 64 :=
  ⟨(.split (.split (.box (-23) (-7) 256) (.box (-23) (-5) 256) (.box (-21) (-7) 256) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))) (.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)) (.split (.box (-19) (-7) 256) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.box (-17) (-7) 256) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))) (.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256))),by decide +kernel⟩

private theorem cover06d19 : Certified face06.2 face06.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover06p20 cover06p21 cover06p22 cover06p23

private theorem cover06p24 : Certified face06.2 face06.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover06p26 : Certified face06.2 face06.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover06p28 : Certified face06.2 face06.1 (-7) (-3) 128 :=
  ⟨(.split (.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)) (.split (.box (-27) (-11) 512) (.box (-27) (-9) 512) (.box (-25) (-11) 512) (.box (-25) (-9) 512))),by decide +kernel⟩

private theorem cover06p29 : Certified face06.2 face06.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.box (-15) (-1) 256) (.split (.split (.box (-55) (-15) 1024) (.box (-55) (-13) 1024) (.box (-53) (-15) 1024) (.box (-53) (-13) 1024)) (.box (-27) (-5) 512) (.split (.box (-51) (-15) 1024) (.box (-51) (-13) 1024) (.box (-49) (-15) 1024) (.box (-49) (-13) 1024)) (.split (.box (-51) (-11) 1024) (.box (-51) (-9) 1024) (.box (-49) (-11) 1024) (.box (-49) (-9) 1024))) (.split (.box (-27) (-3) 512) (.box (-27) (-1) 512) (.box (-25) (-3) 512) (.box (-25) (-1) 512))),by decide +kernel⟩

private theorem cover06p30 : Certified face06.2 face06.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.box (-23) (-9) 512) (.box (-21) (-11) 512) (.box (-21) (-9) 512)) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover06p32 : Certified face06.2 face06.1 (-11) (-3) 256 :=
  ⟨(.split (.split (.box (-47) (-15) 1024) (.box (-47) (-13) 1024) (.box (-45) (-15) 1024) (.box (-45) (-13) 1024)) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.split (.box (-43) (-15) 1024) (.box (-43) (-13) 1024) (.box (-41) (-15) 1024) (.box (-41) (-13) 1024)) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.box (-41) (-11) 1024) (.box (-41) (-9) 1024))),by decide +kernel⟩

private theorem cover06p33 : Certified face06.2 face06.1 (-11) (-1) 256 :=
  ⟨(.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.split (.box (-43) (-7) 1024) (.box (-43) (-5) 1024) (.box (-41) (-7) 1024) (.box (-41) (-5) 1024)) (.box (-21) (-1) 512)),by decide +kernel⟩

private theorem cover06p34 : Certified face06.2 face06.1 (-9) (-3) 256 :=
  ⟨(.split (.split (.box (-39) (-15) 1024) (.box (-39) (-13) 1024) (.box (-37) (-15) 1024) (.box (-37) (-13) 1024)) (.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.box (-37) (-11) 1024) (.split (.box (-75) (-19) 2048) (.box (-75) (-17) 2048) (.box (-73) (-19) 2048) (.box (-73) (-17) 2048))) (.split (.box (-35) (-15) 1024) (.box (-35) (-13) 1024) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)) (.split (.box (-35) (-11) 1024) (.split (.box (-71) (-19) 2048) (.box (-71) (-17) 2048) (.box (-69) (-19) 2048) (.box (-69) (-17) 2048)) (.box (-33) (-11) 1024) (.split (.box (-67) (-19) 2048) (.box (-67) (-17) 2048) (.box (-65) (-19) 2048) (.box (-65) (-17) 2048)))),by decide +kernel⟩

private theorem cover06p35 : Certified face06.2 face06.1 (-9) (-1) 256 :=
  ⟨(.split (.split (.box (-39) (-7) 1024) (.box (-39) (-5) 1024) (.box (-37) (-7) 1024) (.box (-37) (-5) 1024)) (.box (-19) (-1) 512) (.split (.box (-35) (-7) 1024) (.box (-35) (-5) 1024) (.box (-33) (-7) 1024) (.box (-33) (-5) 1024)) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover06d31 : Certified face06.2 face06.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover06p32 cover06p33 cover06p34 cover06p35

private theorem cover06d27 : Certified face06.2 face06.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover06p28 cover06p29 cover06p30 cover06d31

private theorem cover06p36 : Certified face06.2 face06.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover06p38 : Certified face06.2 face06.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover06p40 : Certified face06.2 face06.1 (-7) (-3) 256 :=
  ⟨(.split (.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)) (.split (.box (-31) (-11) 1024) (.split (.box (-63) (-19) 2048) (.box (-63) (-17) 2048) (.box (-61) (-19) 2048) (.box (-61) (-17) 2048)) (.box (-29) (-11) 1024) (.split (.box (-59) (-19) 2048) (.box (-59) (-17) 2048) (.box (-57) (-19) 2048) (.box (-57) (-17) 2048))) (.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)) (.split (.box (-27) (-11) 1024) (.split (.box (-55) (-19) 2048) (.box (-55) (-17) 2048) (.box (-53) (-19) 2048) (.box (-53) (-17) 2048)) (.box (-25) (-11) 1024) (.split (.box (-51) (-19) 2048) (.box (-51) (-17) 2048) (.box (-49) (-19) 2048) (.box (-49) (-17) 2048)))),by decide +kernel⟩

private theorem cover06p41 : Certified face06.2 face06.1 (-7) (-1) 256 :=
  ⟨(.split (.split (.box (-31) (-7) 1024) (.box (-31) (-5) 1024) (.box (-29) (-7) 1024) (.box (-29) (-5) 1024)) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.box (-25) (-7) 1024) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover06p42 : Certified face06.2 face06.1 (-5) (-3) 256 :=
  ⟨(.split (.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)) (.split (.box (-23) (-11) 1024) (.box (-23) (-9) 1024) (.box (-21) (-11) 1024) (.box (-21) (-9) 1024)) (.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)) (.split (.box (-19) (-11) 1024) (.box (-19) (-9) 1024) (.box (-17) (-11) 1024) (.box (-17) (-9) 1024))),by decide +kernel⟩

private theorem cover06p43 : Certified face06.2 face06.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.box (-17) (-7) 1024) (.box (-17) (-5) 1024)) (.box (-9) (-1) 512)),by decide +kernel⟩

private theorem cover06d39 : Certified face06.2 face06.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover06p40 cover06p41 cover06p42 cover06p43

private theorem cover06p44 : Certified face06.2 face06.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover06p46 : Certified face06.2 face06.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.box (-15) (-9) 1024) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover06p47 : Certified face06.2 face06.1 (-3) (-1) 256 :=
  ⟨(.split (.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)) (.box (-7) (-1) 512) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem cover06p48 : Certified face06.2 face06.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover06p50 : Certified face06.2 face06.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover06p51 : Certified face06.2 face06.1 (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.box (-9) (-5) 2048)) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.box (-9) (-3) 2048) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover06p52 : Certified face06.2 face06.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.box (-3) (-5) 1024) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover06p54 : Certified face06.2 face06.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.box (-5) (-5) 2048)),by decide +kernel⟩

private theorem cover06p55 : Certified face06.2 face06.1 (-3) (-1) 1024 :=
  ⟨(.split (.split (.box (-15) (-7) 4096) (.box (-15) (-5) 4096) (.split (.box (-27) (-15) 8192) (.box (-27) (-13) 8192) (.box (-25) (-15) 8192) (.box (-25) (-13) 8192)) (.box (-13) (-5) 4096)) (.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)) (.split (.box (-11) (-7) 4096) (.split (.box (-23) (-11) 8192) (.box (-23) (-9) 8192) (.box (-21) (-11) 8192) (.box (-21) (-9) 8192)) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)) (.split (.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.box (-21) (-7) 8192) (.box (-21) (-5) 8192)) (.box (-11) (-1) 4096) (.split (.box (-19) (-7) 8192) (.box (-19) (-5) 8192) (.box (-17) (-7) 8192) (.box (-17) (-5) 8192)) (.split (.box (-19) (-3) 8192) (.box (-19) (-1) 8192) (.box (-17) (-3) 8192) (.box (-17) (-1) 8192)))),by decide +kernel⟩

private theorem cover06p56 : Certified face06.2 face06.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover06p57 : Certified face06.2 face06.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover06d53 : Certified face06.2 face06.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover06p54 cover06p55 cover06p56 cover06p57

private theorem cover06d49 : Certified face06.2 face06.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover06p50 cover06p51 cover06p52 cover06d53

private theorem cover06d45 : Certified face06.2 face06.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover06p46 cover06p47 cover06p48 cover06d49

private theorem cover06d37 : Certified face06.2 face06.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover06p38 cover06d39 cover06p44 cover06d45

private theorem cover06d25 : Certified face06.2 face06.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover06p26 cover06d27 cover06p36 cover06d37

private theorem cover06d17 : Certified face06.2 face06.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover06p18 cover06d19 cover06p24 cover06d25

private theorem cover06d9 : Certified face06.2 face06.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover06p10 cover06d11 cover06p16 cover06d17

private theorem cover06d5 : Certified face06.2 face06.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover06p6 cover06p7 cover06p8 cover06d9

private theorem cover06d1 : Certified face06.2 face06.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover06p2 cover06p3 cover06p4 cover06d5

private theorem cover06p59 : Certified face06.2 face06.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover06p60 : Certified face06.2 face06.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover06p62 : Certified face06.2 face06.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.box (-5) 1 16) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover06p63 : Certified face06.2 face06.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover06p65 : Certified face06.2 face06.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover06p66 : Certified face06.2 face06.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover06p68 : Certified face06.2 face06.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.split (.box (-27) 5 256) (.box (-27) 7 256) (.box (-25) 5 256) (.box (-25) 7 256))) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover06p69 : Certified face06.2 face06.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover06p72 : Certified face06.2 face06.1 (-7) 1 128 :=
  ⟨(.split (.box (-15) 1 256) (.box (-15) 3 256) (.split (.box (-27) 1 512) (.box (-27) 3 512) (.box (-25) 1 512) (.box (-25) 3 512)) (.split (.box (-27) 5 512) (.box (-27) 7 512) (.box (-25) 5 512) (.box (-25) 7 512))),by decide +kernel⟩

private theorem cover06p73 : Certified face06.2 face06.1 (-7) 3 128 :=
  ⟨(.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)),by decide +kernel⟩

private theorem cover06p74 : Certified face06.2 face06.1 (-5) 1 128 :=
  ⟨(.split (.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)) (.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.box (-17) 3 512)) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))),by decide +kernel⟩

private theorem cover06p75 : Certified face06.2 face06.1 (-5) 3 128 :=
  ⟨(.split (.split (.box (-23) 9 512) (.box (-23) 11 512) (.box (-21) 9 512) (.box (-21) 11 512)) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.box (-9) 7 256)),by decide +kernel⟩

private theorem cover06d71 : Certified face06.2 face06.1 (-3) 1 64 :=
  merge (-3) 1 64 cover06p72 cover06p73 cover06p74 cover06p75

private theorem cover06p76 : Certified face06.2 face06.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover06p79 : Certified face06.2 face06.1 (-7) 1 256 :=
  ⟨(.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.split (.box (-27) 5 1024) (.box (-27) 7 1024) (.box (-25) 5 1024) (.box (-25) 7 1024))),by decide +kernel⟩

private theorem cover06p80 : Certified face06.2 face06.1 (-7) 3 256 :=
  ⟨(.split (.box (-15) 5 512) (.box (-15) 7 512) (.split (.box (-27) 9 1024) (.box (-27) 11 1024) (.box (-25) 9 1024) (.box (-25) 11 1024)) (.box (-13) 7 512)),by decide +kernel⟩

private theorem cover06p82 : Certified face06.2 face06.1 (-11) 1 512 :=
  ⟨(.box (-11) 1 512),by decide +kernel⟩

private theorem cover06p83 : Certified face06.2 face06.1 (-11) 3 512 :=
  ⟨(.split (.box (-23) 5 1024) (.box (-23) 7 1024) (.box (-21) 5 1024) (.box (-21) 7 1024)),by decide +kernel⟩

private theorem cover06p84 : Certified face06.2 face06.1 (-9) 1 512 :=
  ⟨(.box (-9) 1 512),by decide +kernel⟩

private theorem cover06p86 : Certified face06.2 face06.1 (-19) 5 1024 :=
  ⟨(.box (-19) 5 1024),by decide +kernel⟩

private theorem cover06p87 : Certified face06.2 face06.1 (-19) 7 1024 :=
  ⟨(.split (.box (-39) 13 2048) (.box (-39) 15 2048) (.box (-37) 13 2048) (.box (-37) 15 2048)),by decide +kernel⟩

private theorem cover06p88 : Certified face06.2 face06.1 (-17) 5 1024 :=
  ⟨(.box (-17) 5 1024),by decide +kernel⟩

private theorem cover06p90 : Certified face06.2 face06.1 (-35) 13 2048 :=
  ⟨(.split (.box (-71) 25 4096) (.box (-71) 27 4096) (.box (-69) 25 4096) (.box (-69) 27 4096)),by decide +kernel⟩

private theorem cover06p91 : Certified face06.2 face06.1 (-35) 15 2048 :=
  ⟨(.split (.box (-71) 29 4096) (.box (-71) 31 4096) (.split (.box (-139) 57 8192) (.box (-139) 59 8192) (.box (-137) 57 8192) (.box (-137) 59 8192)) (.split (.box (-139) 61 8192) (.box (-139) 63 8192) (.split (.box (-275) 121 16384) (.box (-275) 123 16384) (.box (-273) 121 16384) (.box (-273) 123 16384)) (.box (-137) 63 8192))),by decide +kernel⟩

private theorem cover06p92 : Certified face06.2 face06.1 (-33) 13 2048 :=
  ⟨(.split (.box (-67) 25 4096) (.box (-67) 27 4096) (.box (-65) 25 4096) (.box (-65) 27 4096)),by decide +kernel⟩

private theorem cover06p94 : Certified face06.2 face06.1 (-67) 29 4096 :=
  ⟨(.split (.box (-135) 57 8192) (.split (.box (-271) 117 16384) (.split (.box (-543) 237 32768) (.box (-543) 239 32768) (.box (-541) 237 32768) (.box (-541) 239 32768)) (.box (-269) 117 16384) (.split (.box (-539) 237 32768) (.box (-539) 239 32768) (.box (-537) 237 32768) (.box (-537) 239 32768))) (.box (-133) 57 8192) (.split (.box (-267) 117 16384) (.split (.box (-535) 237 32768) (.box (-535) 239 32768) (.box (-533) 237 32768) (.box (-533) 239 32768)) (.box (-265) 117 16384) (.box (-265) 119 16384))),by decide +kernel⟩

private theorem cover06p95 : Certified face06.2 face06.1 (-67) 31 4096 :=
  ⟨(.split (.split (.split (.box (-543) 241 32768) (.box (-543) 243 32768) (.box (-541) 241 32768) (.box (-541) 243 32768)) (.box (-271) 123 16384) (.split (.box (-539) 241 32768) (.box (-539) 243 32768) (.box (-537) 241 32768) (.box (-537) 243 32768)) (.box (-269) 123 16384)) (.box (-135) 63 8192) (.split (.split (.box (-535) 241 32768) (.box (-535) 243 32768) (.box (-533) 241 32768) (.box (-533) 243 32768)) (.box (-267) 123 16384) (.box (-265) 121 16384) (.box (-265) 123 16384)) (.box (-133) 63 8192)),by decide +kernel⟩

private theorem cover06p96 : Certified face06.2 face06.1 (-65) 29 4096 :=
  ⟨(.split (.box (-131) 57 8192) (.box (-131) 59 8192) (.box (-129) 57 8192) (.box (-129) 59 8192)),by decide +kernel⟩

private theorem cover06p97 : Certified face06.2 face06.1 (-65) 31 4096 :=
  ⟨(.split (.box (-131) 61 8192) (.box (-131) 63 8192) (.box (-129) 61 8192) (.box (-129) 63 8192)),by decide +kernel⟩

private theorem cover06d93 : Certified face06.2 face06.1 (-33) 15 2048 :=
  merge (-33) 15 2048 cover06p94 cover06p95 cover06p96 cover06p97

private theorem cover06d89 : Certified face06.2 face06.1 (-17) 7 1024 :=
  merge (-17) 7 1024 cover06p90 cover06p91 cover06p92 cover06d93

private theorem cover06d85 : Certified face06.2 face06.1 (-9) 3 512 :=
  merge (-9) 3 512 cover06p86 cover06p87 cover06p88 cover06d89

private theorem cover06d81 : Certified face06.2 face06.1 (-5) 1 256 :=
  merge (-5) 1 256 cover06p82 cover06p83 cover06p84 cover06d85

private theorem cover06p98 : Certified face06.2 face06.1 (-5) 3 256 :=
  ⟨(.split (.split (.box (-23) 9 1024) (.box (-23) 11 1024) (.box (-21) 9 1024) (.box (-21) 11 1024)) (.split (.box (-23) 13 1024) (.box (-23) 15 1024) (.box (-21) 13 1024) (.box (-21) 15 1024)) (.split (.split (.box (-39) 17 2048) (.box (-39) 19 2048) (.box (-37) 17 2048) (.box (-37) 19 2048)) (.box (-19) 11 1024) (.split (.split (.box (-71) 33 4096) (.box (-71) 35 4096) (.box (-69) 33 4096) (.box (-69) 35 4096)) (.box (-35) 19 2048) (.split (.box (-67) 33 4096) (.box (-67) 35 4096) (.box (-65) 33 4096) (.box (-65) 35 4096)) (.box (-33) 19 2048)) (.box (-17) 11 1024)) (.split (.box (-19) 13 1024) (.box (-19) 15 1024) (.box (-17) 13 1024) (.box (-17) 15 1024))),by decide +kernel⟩

private theorem cover06d78 : Certified face06.2 face06.1 (-3) 1 128 :=
  merge (-3) 1 128 cover06p79 cover06p80 cover06d81 cover06p98

private theorem cover06p99 : Certified face06.2 face06.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover06p101 : Certified face06.2 face06.1 (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.split (.box (-15) 5 1024) (.split (.box (-31) 13 2048) (.box (-31) 15 2048) (.box (-29) 13 2048) (.box (-29) 15 2048)) (.box (-13) 5 1024) (.box (-13) 7 1024)) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover06p102 : Certified face06.2 face06.1 (-3) 3 256 :=
  ⟨(.split (.split (.split (.box (-31) 17 2048) (.box (-31) 19 2048) (.box (-29) 17 2048) (.box (-29) 19 2048)) (.box (-15) 11 1024) (.box (-13) 9 1024) (.box (-13) 11 1024)) (.split (.box (-15) 13 1024) (.box (-15) 15 1024) (.box (-13) 13 1024) (.box (-13) 15 1024)) (.split (.box (-11) 9 1024) (.box (-11) 11 1024) (.box (-9) 9 1024) (.box (-9) 11 1024)) (.box (-5) 7 512)),by decide +kernel⟩

private theorem cover06p104 : Certified face06.2 face06.1 (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem cover06p105 : Certified face06.2 face06.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover06p107 : Certified face06.2 face06.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.split (.box (-19) 1 8192) (.box (-19) 3 8192) (.box (-17) 1 8192) (.box (-17) 3 8192)) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem cover06p108 : Certified face06.2 face06.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover06p110 : Certified face06.2 face06.1 (-3) 1 2048 :=
  ⟨(.split (.split (.box (-15) 1 8192) (.box (-15) 3 8192) (.box (-13) 1 8192) (.box (-13) 3 8192)) (.split (.box (-15) 5 8192) (.box (-15) 7 8192) (.box (-13) 5 8192) (.box (-13) 7 8192)) (.box (-5) 1 4096) (.split (.box (-11) 5 8192) (.box (-11) 7 8192) (.box (-9) 5 8192) (.box (-9) 7 8192))),by decide +kernel⟩

private theorem cover06p111 : Certified face06.2 face06.1 (-3) 3 2048 :=
  ⟨(.split (.split (.box (-15) 9 8192) (.box (-15) 11 8192) (.box (-13) 9 8192) (.box (-13) 11 8192)) (.box (-7) 7 4096) (.split (.box (-11) 9 8192) (.box (-11) 11 8192) (.box (-9) 9 8192) (.box (-9) 11 8192)) (.split (.box (-11) 13 8192) (.box (-11) 15 8192) (.box (-9) 13 8192) (.box (-9) 15 8192))),by decide +kernel⟩

private theorem cover06p112 : Certified face06.2 face06.1 (-1) 1 2048 :=
  ⟨(.split (.box (-3) 1 4096) (.box (-3) 3 4096) (.box (-1) 1 4096) (.box (-1) 3 4096)),by decide +kernel⟩

private theorem cover06p113 : Certified face06.2 face06.1 (-1) 3 2048 :=
  ⟨(.split (.box (-3) 5 4096) (.split (.box (-7) 13 8192) (.box (-7) 15 8192) (.box (-5) 13 8192) (.box (-5) 15 8192)) (.box (-1) 5 4096) (.box (-1) 7 4096)),by decide +kernel⟩

private theorem cover06d109 : Certified face06.2 face06.1 (-1) 1 1024 :=
  merge (-1) 1 1024 cover06p110 cover06p111 cover06p112 cover06p113

private theorem cover06p114 : Certified face06.2 face06.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.box (-3) 7 2048) (.split (.split (.box (-7) 17 8192) (.box (-7) 19 8192) (.box (-5) 17 8192) (.box (-5) 19 8192)) (.split (.box (-7) 21 8192) (.box (-7) 23 8192) (.box (-5) 21 8192) (.box (-5) 23 8192)) (.box (-1) 9 4096) (.split (.box (-3) 21 8192) (.box (-3) 23 8192) (.box (-1) 21 8192) (.box (-1) 23 8192))) (.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.split (.box (-3) 25 8192) (.box (-3) 27 8192) (.box (-1) 25 8192) (.box (-1) 27 8192)) (.split (.box (-3) 29 8192) (.box (-3) 31 8192) (.box (-1) 29 8192) (.box (-1) 31 8192)))),by decide +kernel⟩

private theorem cover06d106 : Certified face06.2 face06.1 (-1) 1 512 :=
  merge (-1) 1 512 cover06p107 cover06p108 cover06d109 cover06p114

private theorem cover06p115 : Certified face06.2 face06.1 (-1) 3 512 :=
  ⟨(.split (.box (-3) 5 1024) (.box (-3) 7 1024) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.split (.box (-3) 21 4096) (.box (-3) 23 4096) (.box (-1) 21 4096) (.box (-1) 23 4096))) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover06d103 : Certified face06.2 face06.1 (-1) 1 256 :=
  merge (-1) 1 256 cover06p104 cover06p105 cover06d106 cover06p115

private theorem cover06p116 : Certified face06.2 face06.1 (-1) 3 256 :=
  ⟨(.split (.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)) (.box (-3) 7 512) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.box (-1) 9 1024) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover06d100 : Certified face06.2 face06.1 (-1) 1 128 :=
  merge (-1) 1 128 cover06p101 cover06p102 cover06d103 cover06p116

private theorem cover06p118 : Certified face06.2 face06.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover06p119 : Certified face06.2 face06.1 (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem cover06p120 : Certified face06.2 face06.1 (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.split (.box (-3) 37 2048) (.box (-3) 39 2048) (.box (-1) 37 2048) (.box (-1) 39 2048))) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover06p121 : Certified face06.2 face06.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.split (.box (-3) 49 2048) (.box (-3) 51 2048) (.box (-1) 49 2048) (.box (-1) 51 2048)) (.split (.box (-3) 53 2048) (.box (-3) 55 2048) (.box (-1) 53 2048) (.box (-1) 55 2048))) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover06d117 : Certified face06.2 face06.1 (-1) 3 128 :=
  merge (-1) 3 128 cover06p118 cover06p119 cover06p120 cover06p121

private theorem cover06d77 : Certified face06.2 face06.1 (-1) 1 64 :=
  merge (-1) 1 64 cover06d78 cover06p99 cover06d100 cover06d117

private theorem cover06p122 : Certified face06.2 face06.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover06d70 : Certified face06.2 face06.1 (-1) 1 32 :=
  merge (-1) 1 32 cover06d71 cover06p76 cover06d77 cover06p122

private theorem cover06p123 : Certified face06.2 face06.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover06d67 : Certified face06.2 face06.1 (-1) 1 16 :=
  merge (-1) 1 16 cover06p68 cover06p69 cover06d70 cover06p123

private theorem cover06p124 : Certified face06.2 face06.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover06d64 : Certified face06.2 face06.1 (-1) 1 8 :=
  merge (-1) 1 8 cover06p65 cover06p66 cover06d67 cover06p124

private theorem cover06p125 : Certified face06.2 face06.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover06d61 : Certified face06.2 face06.1 (-1) 1 4 :=
  merge (-1) 1 4 cover06p62 cover06p63 cover06d64 cover06p125

private theorem cover06p126 : Certified face06.2 face06.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover06d58 : Certified face06.2 face06.1 (-1) 1 2 :=
  merge (-1) 1 2 cover06p59 cover06p60 cover06d61 cover06p126

private theorem cover06p128 : Certified face06.2 face06.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover06p130 : Certified face06.2 face06.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover06p132 : Certified face06.2 face06.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover06p134 : Certified face06.2 face06.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover06p135 : Certified face06.2 face06.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover06p136 : Certified face06.2 face06.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover06p137 : Certified face06.2 face06.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover06d133 : Certified face06.2 face06.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover06p134 cover06p135 cover06p136 cover06p137

private theorem cover06p138 : Certified face06.2 face06.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover06p139 : Certified face06.2 face06.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover06d131 : Certified face06.2 face06.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover06p132 cover06d133 cover06p138 cover06p139

private theorem cover06p140 : Certified face06.2 face06.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover06p141 : Certified face06.2 face06.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover06d129 : Certified face06.2 face06.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover06p130 cover06d131 cover06p140 cover06p141

private theorem cover06p142 : Certified face06.2 face06.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover06p143 : Certified face06.2 face06.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover06d127 : Certified face06.2 face06.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover06p128 cover06d129 cover06p142 cover06p143

private theorem cover06p152 : Certified face06.2 face06.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)) (.split (.box 1 13 4096) (.box 1 15 4096) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover06p154 : Certified face06.2 face06.1 1 5 1024 :=
  ⟨(.split (.split (.split (.box 1 33 8192) (.box 1 35 8192) (.box 3 33 8192) (.box 3 35 8192)) (.split (.box 1 37 8192) (.box 1 39 8192) (.box 3 37 8192) (.box 3 39 8192)) (.box 3 17 4096) (.box 3 19 4096)) (.split (.box 1 21 4096) (.box 1 23 4096) (.box 3 21 4096) (.box 3 23 4096)) (.split (.box 5 17 4096) (.box 5 19 4096) (.box 7 17 4096) (.box 7 19 4096)) (.split (.box 5 21 4096) (.box 5 23 4096) (.box 7 21 4096) (.box 7 23 4096))),by decide +kernel⟩

private theorem cover06p155 : Certified face06.2 face06.1 1 7 1024 :=
  ⟨(.split (.split (.box 1 25 4096) (.box 1 27 4096) (.box 3 25 4096) (.box 3 27 4096)) (.split (.box 1 29 4096) (.box 1 31 4096) (.box 3 29 4096) (.box 3 31 4096)) (.split (.box 5 25 4096) (.box 5 27 4096) (.box 7 25 4096) (.box 7 27 4096)) (.split (.box 5 29 4096) (.box 5 31 4096) (.box 7 29 4096) (.box 7 31 4096))),by decide +kernel⟩

private theorem cover06p156 : Certified face06.2 face06.1 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem cover06p157 : Certified face06.2 face06.1 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem cover06d153 : Certified face06.2 face06.1 1 3 512 :=
  merge 1 3 512 cover06p154 cover06p155 cover06p156 cover06p157

private theorem cover06p158 : Certified face06.2 face06.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover06p159 : Certified face06.2 face06.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover06d151 : Certified face06.2 face06.1 1 1 256 :=
  merge 1 1 256 cover06p152 cover06d153 cover06p158 cover06p159

private theorem cover06p161 : Certified face06.2 face06.1 1 5 512 :=
  ⟨(.split (.split (.split (.box 1 33 4096) (.box 1 35 4096) (.box 3 33 4096) (.box 3 35 4096)) (.box 1 19 2048) (.split (.box 5 33 4096) (.box 5 35 4096) (.box 7 33 4096) (.box 7 35 4096)) (.split (.box 5 37 4096) (.box 5 39 4096) (.box 7 37 4096) (.box 7 39 4096))) (.split (.box 1 21 2048) (.box 1 23 2048) (.split (.box 5 41 4096) (.box 5 43 4096) (.box 7 41 4096) (.box 7 43 4096)) (.split (.box 5 45 4096) (.box 5 47 4096) (.box 7 45 4096) (.box 7 47 4096))) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover06p162 : Certified face06.2 face06.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.split (.box 5 49 4096) (.box 5 51 4096) (.box 7 49 4096) (.box 7 51 4096)) (.split (.box 5 53 4096) (.box 5 55 4096) (.box 7 53 4096) (.box 7 55 4096))) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover06p163 : Certified face06.2 face06.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover06p164 : Certified face06.2 face06.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover06d160 : Certified face06.2 face06.1 1 3 256 :=
  merge 1 3 256 cover06p161 cover06p162 cover06p163 cover06p164

private theorem cover06p165 : Certified face06.2 face06.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover06p166 : Certified face06.2 face06.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover06d150 : Certified face06.2 face06.1 1 1 128 :=
  merge 1 1 128 cover06d151 cover06d160 cover06p165 cover06p166

private theorem cover06p169 : Certified face06.2 face06.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover06p170 : Certified face06.2 face06.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.split (.box 5 81 4096) (.box 5 83 4096) (.box 7 81 4096) (.box 7 83 4096)) (.split (.box 5 85 4096) (.box 5 87 4096) (.box 7 85 4096) (.box 7 87 4096))) (.split (.box 1 45 2048) (.split (.box 1 93 4096) (.box 1 95 4096) (.box 3 93 4096) (.box 3 95 4096)) (.split (.box 5 89 4096) (.box 5 91 4096) (.box 7 89 4096) (.box 7 91 4096)) (.split (.box 5 93 4096) (.box 5 95 4096) (.box 7 93 4096) (.box 7 95 4096))) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover06p171 : Certified face06.2 face06.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover06p172 : Certified face06.2 face06.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.split (.box 9 45 2048) (.box 9 47 2048) (.box 11 45 2048) (.box 11 47 2048)) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover06d168 : Certified face06.2 face06.1 1 5 256 :=
  merge 1 5 256 cover06p169 cover06p170 cover06p171 cover06p172

private theorem cover06p174 : Certified face06.2 face06.1 1 13 512 :=
  ⟨(.split (.split (.split (.box 1 97 4096) (.box 1 99 4096) (.box 3 97 4096) (.box 3 99 4096)) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover06p175 : Certified face06.2 face06.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover06p176 : Certified face06.2 face06.1 3 13 512 :=
  ⟨(.split (.split (.box 9 49 2048) (.box 9 51 2048) (.box 11 49 2048) (.box 11 51 2048)) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover06p177 : Certified face06.2 face06.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover06d173 : Certified face06.2 face06.1 1 7 256 :=
  merge 1 7 256 cover06p174 cover06p175 cover06p176 cover06p177

private theorem cover06p178 : Certified face06.2 face06.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover06p179 : Certified face06.2 face06.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover06d167 : Certified face06.2 face06.1 1 3 128 :=
  merge 1 3 128 cover06d168 cover06d173 cover06p178 cover06p179

private theorem cover06p180 : Certified face06.2 face06.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover06p181 : Certified face06.2 face06.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover06d149 : Certified face06.2 face06.1 1 1 64 :=
  merge 1 1 64 cover06d150 cover06d167 cover06p180 cover06p181

private theorem cover06p182 : Certified face06.2 face06.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.split (.box 5 33 1024) (.box 5 35 1024) (.box 7 33 1024) (.box 7 35 1024)) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover06p183 : Certified face06.2 face06.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover06p184 : Certified face06.2 face06.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover06d148 : Certified face06.2 face06.1 1 1 32 :=
  merge 1 1 32 cover06d149 cover06p182 cover06p183 cover06p184

private theorem cover06p185 : Certified face06.2 face06.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover06p186 : Certified face06.2 face06.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover06p187 : Certified face06.2 face06.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover06d147 : Certified face06.2 face06.1 1 1 16 :=
  merge 1 1 16 cover06d148 cover06p185 cover06p186 cover06p187

private theorem cover06p188 : Certified face06.2 face06.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover06p189 : Certified face06.2 face06.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover06p190 : Certified face06.2 face06.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover06d146 : Certified face06.2 face06.1 1 1 8 :=
  merge 1 1 8 cover06d147 cover06p188 cover06p189 cover06p190

private theorem cover06p191 : Certified face06.2 face06.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover06p192 : Certified face06.2 face06.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover06p193 : Certified face06.2 face06.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover06d145 : Certified face06.2 face06.1 1 1 4 :=
  merge 1 1 4 cover06d146 cover06p191 cover06p192 cover06p193

private theorem cover06p194 : Certified face06.2 face06.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover06p195 : Certified face06.2 face06.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover06p196 : Certified face06.2 face06.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover06d144 : Certified face06.2 face06.1 1 1 2 :=
  merge 1 1 2 cover06d145 cover06p194 cover06p195 cover06p196

private theorem cover06d0 : Certified face06.2 face06.1 0 0 1 :=
  merge 0 0 1 cover06d1 cover06d58 cover06d127 cover06d144

theorem cover06 : Certified face06.2 face06.1 0 0 1 := cover06d0

end Page.Affine.Box
