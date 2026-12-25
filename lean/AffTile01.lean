module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover01p2 : Certified face01.2 face01.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover01p3 : Certified face01.2 face01.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover01p4 : Certified face01.2 face01.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover01p6 : Certified face01.2 face01.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover01p7 : Certified face01.2 face01.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover01p8 : Certified face01.2 face01.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.box (-7) (-9) 32) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover01p10 : Certified face01.2 face01.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover01p12 : Certified face01.2 face01.1 (-7) (-3) 32 :=
  ⟨(.split (.split (.box (-31) (-15) 128) (.box (-31) (-13) 128) (.box (-29) (-15) 128) (.box (-29) (-13) 128)) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.split (.box (-27) (-15) 128) (.box (-27) (-13) 128) (.box (-25) (-15) 128) (.box (-25) (-13) 128)) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover01p13 : Certified face01.2 face01.1 (-7) (-1) 32 :=
  ⟨(.split (.split (.box (-31) (-7) 128) (.box (-31) (-5) 128) (.box (-29) (-7) 128) (.box (-29) (-5) 128)) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover01p14 : Certified face01.2 face01.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover01p16 : Certified face01.2 face01.1 (-11) (-3) 64 :=
  ⟨(.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.split (.box (-43) (-15) 256) (.box (-43) (-13) 256) (.box (-41) (-15) 256) (.box (-41) (-13) 256)) (.box (-21) (-5) 128)),by decide +kernel⟩

private theorem cover01p17 : Certified face01.2 face01.1 (-11) (-1) 64 :=
  ⟨(.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem cover01p18 : Certified face01.2 face01.1 (-9) (-3) 64 :=
  ⟨(.split (.split (.box (-39) (-15) 256) (.box (-39) (-13) 256) (.box (-37) (-15) 256) (.box (-37) (-13) 256)) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.split (.box (-35) (-15) 256) (.box (-35) (-13) 256) (.box (-33) (-15) 256) (.box (-33) (-13) 256)) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))),by decide +kernel⟩

private theorem cover01p19 : Certified face01.2 face01.1 (-9) (-1) 64 :=
  ⟨(.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128)),by decide +kernel⟩

private theorem cover01d15 : Certified face01.2 face01.1 (-5) (-1) 32 :=
  merge (-5) (-1) 32 cover01p16 cover01p17 cover01p18 cover01p19

private theorem cover01d11 : Certified face01.2 face01.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover01p12 cover01p13 cover01p14 cover01d15

private theorem cover01p20 : Certified face01.2 face01.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.box (-7) (-9) 64) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover01p22 : Certified face01.2 face01.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover01p24 : Certified face01.2 face01.1 (-7) (-3) 64 :=
  ⟨(.split (.split (.box (-31) (-15) 256) (.box (-31) (-13) 256) (.box (-29) (-15) 256) (.box (-29) (-13) 256)) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.split (.box (-51) (-19) 512) (.box (-51) (-17) 512) (.box (-49) (-19) 512) (.box (-49) (-17) 512)))),by decide +kernel⟩

private theorem cover01p25 : Certified face01.2 face01.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover01p26 : Certified face01.2 face01.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.split (.box (-47) (-19) 512) (.box (-47) (-17) 512) (.box (-45) (-19) 512) (.box (-45) (-17) 512)) (.box (-21) (-11) 256) (.split (.box (-43) (-19) 512) (.box (-43) (-17) 512) (.box (-41) (-19) 512) (.box (-41) (-17) 512))) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.split (.box (-39) (-19) 512) (.box (-39) (-17) 512) (.box (-37) (-19) 512) (.box (-37) (-17) 512)) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover01p28 : Certified face01.2 face01.1 (-11) (-3) 128 :=
  ⟨(.split (.split (.box (-47) (-15) 512) (.box (-47) (-13) 512) (.box (-45) (-15) 512) (.box (-45) (-13) 512)) (.box (-23) (-5) 256) (.split (.box (-43) (-15) 512) (.box (-43) (-13) 512) (.box (-41) (-15) 512) (.box (-41) (-13) 512)) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover01p29 : Certified face01.2 face01.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover01p30 : Certified face01.2 face01.1 (-9) (-3) 128 :=
  ⟨(.split (.split (.box (-39) (-15) 512) (.box (-39) (-13) 512) (.box (-37) (-15) 512) (.box (-37) (-13) 512)) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.split (.box (-35) (-15) 512) (.split (.box (-71) (-27) 1024) (.box (-71) (-25) 1024) (.box (-69) (-27) 1024) (.box (-69) (-25) 1024)) (.box (-33) (-15) 512) (.split (.box (-67) (-27) 1024) (.box (-67) (-25) 1024) (.box (-65) (-27) 1024) (.box (-65) (-25) 1024))) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem cover01p31 : Certified face01.2 face01.1 (-9) (-1) 128 :=
  ⟨(.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem cover01d27 : Certified face01.2 face01.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover01p28 cover01p29 cover01p30 cover01p31

private theorem cover01d23 : Certified face01.2 face01.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover01p24 cover01p25 cover01p26 cover01d27

private theorem cover01p32 : Certified face01.2 face01.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.box (-7) (-9) 128) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover01p34 : Certified face01.2 face01.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover01p37 : Certified face01.2 face01.1 (-15) (-7) 256 :=
  ⟨(.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)),by decide +kernel⟩

private theorem cover01p38 : Certified face01.2 face01.1 (-15) (-5) 256 :=
  ⟨(.split (.split (.box (-63) (-23) 1024) (.box (-63) (-21) 1024) (.box (-61) (-23) 1024) (.box (-61) (-21) 1024)) (.split (.box (-63) (-19) 1024) (.box (-63) (-17) 1024) (.box (-61) (-19) 1024) (.box (-61) (-17) 1024)) (.split (.box (-59) (-23) 1024) (.box (-59) (-21) 1024) (.box (-57) (-23) 1024) (.box (-57) (-21) 1024)) (.split (.box (-59) (-19) 1024) (.box (-59) (-17) 1024) (.box (-57) (-19) 1024) (.box (-57) (-17) 1024))),by decide +kernel⟩

private theorem cover01p39 : Certified face01.2 face01.1 (-13) (-7) 256 :=
  ⟨(.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)),by decide +kernel⟩

private theorem cover01p40 : Certified face01.2 face01.1 (-13) (-5) 256 :=
  ⟨(.split (.split (.box (-55) (-23) 1024) (.box (-55) (-21) 1024) (.box (-53) (-23) 1024) (.box (-53) (-21) 1024)) (.split (.box (-55) (-19) 1024) (.box (-55) (-17) 1024) (.box (-53) (-19) 1024) (.box (-53) (-17) 1024)) (.split (.box (-51) (-23) 1024) (.box (-51) (-21) 1024) (.box (-49) (-23) 1024) (.box (-49) (-21) 1024)) (.split (.box (-51) (-19) 1024) (.box (-51) (-17) 1024) (.box (-49) (-19) 1024) (.box (-49) (-17) 1024))),by decide +kernel⟩

private theorem cover01d36 : Certified face01.2 face01.1 (-7) (-3) 128 :=
  merge (-7) (-3) 128 cover01p37 cover01p38 cover01p39 cover01p40

private theorem cover01p41 : Certified face01.2 face01.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.box (-15) (-1) 256) (.split (.box (-27) (-7) 512) (.box (-27) (-5) 512) (.split (.box (-51) (-15) 1024) (.box (-51) (-13) 1024) (.box (-49) (-15) 1024) (.box (-49) (-13) 1024)) (.box (-25) (-5) 512)) (.split (.box (-27) (-3) 512) (.box (-27) (-1) 512) (.box (-25) (-3) 512) (.box (-25) (-1) 512))),by decide +kernel⟩

private theorem cover01p42 : Certified face01.2 face01.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.split (.box (-47) (-23) 1024) (.box (-47) (-21) 1024) (.box (-45) (-23) 1024) (.box (-45) (-21) 1024)) (.split (.box (-47) (-19) 1024) (.box (-47) (-17) 1024) (.box (-45) (-19) 1024) (.box (-45) (-17) 1024)) (.box (-21) (-11) 512) (.split (.box (-43) (-19) 1024) (.box (-43) (-17) 1024) (.box (-41) (-19) 1024) (.box (-41) (-17) 1024))) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.split (.box (-39) (-19) 1024) (.box (-39) (-17) 1024) (.box (-37) (-19) 1024) (.box (-37) (-17) 1024)) (.box (-17) (-11) 512) (.split (.box (-35) (-19) 1024) (.box (-35) (-17) 1024) (.box (-33) (-19) 1024) (.box (-33) (-17) 1024)))),by decide +kernel⟩

private theorem cover01p43 : Certified face01.2 face01.1 (-5) (-1) 128 :=
  ⟨(.split (.split (.split (.box (-47) (-15) 1024) (.box (-47) (-13) 1024) (.box (-45) (-15) 1024) (.box (-45) (-13) 1024)) (.box (-23) (-5) 512) (.split (.box (-43) (-15) 1024) (.box (-43) (-13) 1024) (.box (-41) (-15) 1024) (.box (-41) (-13) 1024)) (.box (-21) (-5) 512)) (.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)) (.split (.split (.box (-39) (-15) 1024) (.box (-39) (-13) 1024) (.box (-37) (-15) 1024) (.box (-37) (-13) 1024)) (.box (-19) (-5) 512) (.split (.box (-35) (-15) 1024) (.box (-35) (-13) 1024) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)) (.split (.box (-35) (-11) 1024) (.box (-35) (-9) 1024) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))) (.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512))),by decide +kernel⟩

private theorem cover01d35 : Certified face01.2 face01.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover01d36 cover01p41 cover01p42 cover01p43

private theorem cover01p44 : Certified face01.2 face01.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover01p46 : Certified face01.2 face01.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.split (.box (-31) (-19) 1024) (.box (-31) (-17) 1024) (.box (-29) (-19) 1024) (.box (-29) (-17) 1024)) (.box (-13) (-11) 512) (.split (.box (-27) (-19) 1024) (.box (-27) (-17) 1024) (.box (-25) (-19) 1024) (.box (-25) (-17) 1024))) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover01p48 : Certified face01.2 face01.1 (-7) (-3) 256 :=
  ⟨(.split (.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.split (.box (-55) (-27) 2048) (.box (-55) (-25) 2048) (.box (-53) (-27) 2048) (.box (-53) (-25) 2048)) (.box (-25) (-15) 1024) (.split (.box (-51) (-27) 2048) (.box (-51) (-25) 2048) (.box (-49) (-27) 2048) (.box (-49) (-25) 2048))) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.box (-25) (-11) 1024) (.box (-25) (-9) 1024))),by decide +kernel⟩

private theorem cover01p49 : Certified face01.2 face01.1 (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.box (-13) (-3) 512) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover01p51 : Certified face01.2 face01.1 (-11) (-7) 512 :=
  ⟨(.split (.box (-23) (-15) 1024) (.split (.box (-47) (-27) 2048) (.box (-47) (-25) 2048) (.box (-45) (-27) 2048) (.box (-45) (-25) 2048)) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)),by decide +kernel⟩

private theorem cover01p52 : Certified face01.2 face01.1 (-11) (-5) 512 :=
  ⟨(.split (.box (-23) (-11) 1024) (.box (-23) (-9) 1024) (.split (.box (-43) (-23) 2048) (.box (-43) (-21) 2048) (.box (-41) (-23) 2048) (.box (-41) (-21) 2048)) (.split (.box (-43) (-19) 2048) (.box (-43) (-17) 2048) (.box (-41) (-19) 2048) (.box (-41) (-17) 2048))),by decide +kernel⟩

private theorem cover01p53 : Certified face01.2 face01.1 (-9) (-7) 512 :=
  ⟨(.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)),by decide +kernel⟩

private theorem cover01p54 : Certified face01.2 face01.1 (-9) (-5) 512 :=
  ⟨(.split (.split (.box (-39) (-23) 2048) (.box (-39) (-21) 2048) (.box (-37) (-23) 2048) (.box (-37) (-21) 2048)) (.split (.box (-39) (-19) 2048) (.box (-39) (-17) 2048) (.box (-37) (-19) 2048) (.box (-37) (-17) 2048)) (.split (.box (-35) (-23) 2048) (.box (-35) (-21) 2048) (.box (-33) (-23) 2048) (.box (-33) (-21) 2048)) (.split (.box (-35) (-19) 2048) (.box (-35) (-17) 2048) (.box (-33) (-19) 2048) (.box (-33) (-17) 2048))),by decide +kernel⟩

private theorem cover01d50 : Certified face01.2 face01.1 (-5) (-3) 256 :=
  merge (-5) (-3) 256 cover01p51 cover01p52 cover01p53 cover01p54

private theorem cover01p55 : Certified face01.2 face01.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.split (.box (-35) (-15) 2048) (.box (-35) (-13) 2048) (.box (-33) (-15) 2048) (.box (-33) (-13) 2048)) (.box (-17) (-5) 1024)) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem cover01d47 : Certified face01.2 face01.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover01p48 cover01p49 cover01d50 cover01p55

private theorem cover01p56 : Certified face01.2 face01.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover01p58 : Certified face01.2 face01.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.split (.box (-31) (-23) 2048) (.box (-31) (-21) 2048) (.box (-29) (-23) 2048) (.box (-29) (-21) 2048)) (.split (.box (-31) (-19) 2048) (.box (-31) (-17) 2048) (.box (-29) (-19) 2048) (.box (-29) (-17) 2048)) (.box (-13) (-11) 1024) (.split (.box (-27) (-19) 2048) (.box (-27) (-17) 2048) (.box (-25) (-19) 2048) (.box (-25) (-17) 2048))) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.split (.box (-23) (-19) 2048) (.box (-23) (-17) 2048) (.box (-21) (-19) 2048) (.box (-21) (-17) 2048)) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover01p60 : Certified face01.2 face01.1 (-7) (-3) 512 :=
  ⟨(.split (.split (.box (-31) (-15) 2048) (.box (-31) (-13) 2048) (.box (-29) (-15) 2048) (.box (-29) (-13) 2048)) (.box (-15) (-5) 1024) (.split (.box (-27) (-15) 2048) (.box (-27) (-13) 2048) (.box (-25) (-15) 2048) (.box (-25) (-13) 2048)) (.split (.box (-27) (-11) 2048) (.box (-27) (-9) 2048) (.box (-25) (-11) 2048) (.box (-25) (-9) 2048))),by decide +kernel⟩

private theorem cover01p61 : Certified face01.2 face01.1 (-7) (-1) 512 :=
  ⟨(.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)),by decide +kernel⟩

private theorem cover01p62 : Certified face01.2 face01.1 (-5) (-3) 512 :=
  ⟨(.split (.split (.box (-23) (-15) 2048) (.box (-23) (-13) 2048) (.box (-21) (-15) 2048) (.box (-21) (-13) 2048)) (.split (.box (-23) (-11) 2048) (.box (-23) (-9) 2048) (.box (-21) (-11) 2048) (.box (-21) (-9) 2048)) (.split (.box (-19) (-15) 2048) (.box (-19) (-13) 2048) (.box (-17) (-15) 2048) (.box (-17) (-13) 2048)) (.split (.box (-19) (-11) 2048) (.box (-19) (-9) 2048) (.box (-17) (-11) 2048) (.box (-17) (-9) 2048))),by decide +kernel⟩

private theorem cover01p63 : Certified face01.2 face01.1 (-5) (-1) 512 :=
  ⟨(.split (.split (.box (-23) (-7) 2048) (.box (-23) (-5) 2048) (.box (-21) (-7) 2048) (.box (-21) (-5) 2048)) (.box (-11) (-1) 1024) (.split (.box (-19) (-7) 2048) (.box (-19) (-5) 2048) (.box (-17) (-7) 2048) (.box (-17) (-5) 2048)) (.split (.box (-19) (-3) 2048) (.box (-19) (-1) 2048) (.box (-17) (-3) 2048) (.box (-17) (-1) 2048))),by decide +kernel⟩

private theorem cover01d59 : Certified face01.2 face01.1 (-3) (-1) 256 :=
  merge (-3) (-1) 256 cover01p60 cover01p61 cover01p62 cover01p63

private theorem cover01p64 : Certified face01.2 face01.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover01p66 : Certified face01.2 face01.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.split (.box (-15) (-11) 2048) (.box (-15) (-9) 2048) (.box (-13) (-11) 2048) (.box (-13) (-9) 2048)) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover01p68 : Certified face01.2 face01.1 (-7) (-3) 1024 :=
  ⟨(.split (.split (.box (-31) (-15) 4096) (.box (-31) (-13) 4096) (.box (-29) (-15) 4096) (.box (-29) (-13) 4096)) (.split (.box (-31) (-11) 4096) (.box (-31) (-9) 4096) (.box (-29) (-11) 4096) (.box (-29) (-9) 4096)) (.split (.box (-27) (-15) 4096) (.box (-27) (-13) 4096) (.box (-25) (-15) 4096) (.box (-25) (-13) 4096)) (.split (.box (-27) (-11) 4096) (.box (-27) (-9) 4096) (.box (-25) (-11) 4096) (.box (-25) (-9) 4096))),by decide +kernel⟩

private theorem cover01p69 : Certified face01.2 face01.1 (-7) (-1) 1024 :=
  ⟨(.split (.box (-15) (-3) 2048) (.box (-15) (-1) 2048) (.split (.box (-27) (-7) 4096) (.box (-27) (-5) 4096) (.box (-25) (-7) 4096) (.box (-25) (-5) 4096)) (.box (-13) (-1) 2048)),by decide +kernel⟩

private theorem cover01p70 : Certified face01.2 face01.1 (-5) (-3) 1024 :=
  ⟨(.split (.split (.box (-23) (-15) 4096) (.box (-23) (-13) 4096) (.box (-21) (-15) 4096) (.box (-21) (-13) 4096)) (.split (.box (-23) (-11) 4096) (.box (-23) (-9) 4096) (.split (.box (-43) (-23) 8192) (.box (-43) (-21) 8192) (.box (-41) (-23) 8192) (.box (-41) (-21) 8192)) (.split (.box (-43) (-19) 8192) (.box (-43) (-17) 8192) (.box (-41) (-19) 8192) (.box (-41) (-17) 8192))) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.split (.box (-39) (-19) 8192) (.box (-39) (-17) 8192) (.box (-37) (-19) 8192) (.split (.box (-75) (-35) 16384) (.box (-75) (-33) 16384) (.box (-73) (-35) 16384) (.box (-73) (-33) 16384))) (.box (-17) (-11) 4096) (.split (.box (-35) (-19) 8192) (.box (-35) (-17) 8192) (.box (-33) (-19) 8192) (.box (-33) (-17) 8192)))),by decide +kernel⟩

private theorem cover01p72 : Certified face01.2 face01.1 (-11) (-3) 2048 :=
  ⟨(.split (.box (-23) (-7) 4096) (.box (-23) (-5) 4096) (.split (.box (-43) (-15) 8192) (.box (-43) (-13) 8192) (.box (-41) (-15) 8192) (.box (-41) (-13) 8192)) (.box (-21) (-5) 4096)),by decide +kernel⟩

private theorem cover01p73 : Certified face01.2 face01.1 (-11) (-1) 2048 :=
  ⟨(.split (.box (-23) (-3) 4096) (.box (-23) (-1) 4096) (.box (-21) (-3) 4096) (.box (-21) (-1) 4096)),by decide +kernel⟩

private theorem cover01p74 : Certified face01.2 face01.1 (-9) (-3) 2048 :=
  ⟨(.split (.split (.box (-39) (-15) 8192) (.box (-39) (-13) 8192) (.box (-37) (-15) 8192) (.box (-37) (-13) 8192)) (.split (.box (-39) (-11) 8192) (.box (-39) (-9) 8192) (.box (-37) (-11) 8192) (.box (-37) (-9) 8192)) (.split (.split (.box (-71) (-31) 16384) (.box (-71) (-29) 16384) (.box (-69) (-31) 16384) (.box (-69) (-29) 16384)) (.box (-35) (-13) 8192) (.box (-33) (-15) 8192) (.split (.box (-67) (-27) 16384) (.box (-67) (-25) 16384) (.box (-65) (-27) 16384) (.box (-65) (-25) 16384))) (.split (.box (-35) (-11) 8192) (.box (-35) (-9) 8192) (.box (-33) (-11) 8192) (.box (-33) (-9) 8192))),by decide +kernel⟩

private theorem cover01p75 : Certified face01.2 face01.1 (-9) (-1) 2048 :=
  ⟨(.split (.box (-19) (-3) 4096) (.box (-19) (-1) 4096) (.split (.box (-35) (-7) 8192) (.box (-35) (-5) 8192) (.box (-33) (-7) 8192) (.box (-33) (-5) 8192)) (.box (-17) (-1) 4096)),by decide +kernel⟩

private theorem cover01d71 : Certified face01.2 face01.1 (-5) (-1) 1024 :=
  merge (-5) (-1) 1024 cover01p72 cover01p73 cover01p74 cover01p75

private theorem cover01d67 : Certified face01.2 face01.1 (-3) (-1) 512 :=
  merge (-3) (-1) 512 cover01p68 cover01p69 cover01p70 cover01d71

private theorem cover01p76 : Certified face01.2 face01.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover01p78 : Certified face01.2 face01.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover01p79 : Certified face01.2 face01.1 (-3) (-1) 1024 :=
  ⟨(.split (.split (.box (-15) (-7) 4096) (.split (.box (-31) (-11) 8192) (.box (-31) (-9) 8192) (.box (-29) (-11) 8192) (.box (-29) (-9) 8192)) (.box (-13) (-7) 4096) (.box (-13) (-5) 4096)) (.split (.split (.box (-31) (-7) 8192) (.box (-31) (-5) 8192) (.box (-29) (-7) 8192) (.box (-29) (-5) 8192)) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)) (.split (.box (-11) (-7) 4096) (.box (-11) (-5) 4096) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)) (.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.box (-9) (-3) 4096) (.box (-9) (-1) 4096))),by decide +kernel⟩

private theorem cover01p80 : Certified face01.2 face01.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover01p81 : Certified face01.2 face01.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover01d77 : Certified face01.2 face01.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover01p78 cover01p79 cover01p80 cover01p81

private theorem cover01d65 : Certified face01.2 face01.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover01p66 cover01d67 cover01p76 cover01d77

private theorem cover01d57 : Certified face01.2 face01.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover01p58 cover01d59 cover01p64 cover01d65

private theorem cover01d45 : Certified face01.2 face01.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover01p46 cover01d47 cover01p56 cover01d57

private theorem cover01d33 : Certified face01.2 face01.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover01p34 cover01d35 cover01p44 cover01d45

private theorem cover01d21 : Certified face01.2 face01.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover01p22 cover01d23 cover01p32 cover01d33

private theorem cover01d9 : Certified face01.2 face01.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover01p10 cover01d11 cover01p20 cover01d21

private theorem cover01d5 : Certified face01.2 face01.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover01p6 cover01p7 cover01p8 cover01d9

private theorem cover01d1 : Certified face01.2 face01.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover01p2 cover01p3 cover01p4 cover01d5

private theorem cover01p83 : Certified face01.2 face01.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover01p84 : Certified face01.2 face01.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover01p86 : Certified face01.2 face01.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.split (.box (-19) 1 64) (.box (-19) 3 64) (.box (-17) 1 64) (.box (-17) 3 64)) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover01p87 : Certified face01.2 face01.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover01p89 : Certified face01.2 face01.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover01p90 : Certified face01.2 face01.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover01p92 : Certified face01.2 face01.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover01p93 : Certified face01.2 face01.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover01p95 : Certified face01.2 face01.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)) (.split (.box (-11) 1 256) (.box (-11) 3 256) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.box (-17) 3 512)) (.box (-9) 3 256)) (.split (.box (-11) 5 256) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.split (.box (-19) 13 512) (.box (-19) 15 512) (.box (-17) 13 512) (.box (-17) 15 512)))),by decide +kernel⟩

private theorem cover01p96 : Certified face01.2 face01.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover01p98 : Certified face01.2 face01.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.split (.box (-15) 5 512) (.box (-15) 7 512) (.box (-13) 5 512) (.box (-13) 7 512)) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512))),by decide +kernel⟩

private theorem cover01p99 : Certified face01.2 face01.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.split (.box (-23) 25 1024) (.box (-23) 27 1024) (.box (-21) 25 1024) (.box (-21) 27 1024)) (.box (-11) 15 512) (.split (.box (-19) 25 1024) (.box (-19) 27 1024) (.box (-17) 25 1024) (.box (-17) 27 1024)) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover01p101 : Certified face01.2 face01.1 (-3) 1 256 :=
  ⟨(.split (.split (.box (-15) 1 1024) (.box (-15) 3 1024) (.box (-13) 1 1024) (.box (-13) 3 1024)) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover01p102 : Certified face01.2 face01.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem cover01p104 : Certified face01.2 face01.1 (-3) 1 512 :=
  ⟨(.split (.split (.box (-15) 1 2048) (.box (-15) 3 2048) (.box (-13) 1 2048) (.box (-13) 3 2048)) (.box (-7) 3 1024) (.split (.box (-11) 1 2048) (.box (-11) 3 2048) (.split (.box (-19) 1 4096) (.box (-19) 3 4096) (.box (-17) 1 4096) (.box (-17) 3 4096)) (.split (.box (-19) 5 4096) (.box (-19) 7 4096) (.box (-17) 5 4096) (.box (-17) 7 4096))) (.split (.box (-11) 5 2048) (.box (-11) 7 2048) (.box (-9) 5 2048) (.box (-9) 7 2048))),by decide +kernel⟩

private theorem cover01p105 : Certified face01.2 face01.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.split (.box (-11) 9 2048) (.box (-11) 11 2048) (.box (-9) 9 2048) (.box (-9) 11 2048)) (.split (.box (-11) 13 2048) (.box (-11) 15 2048) (.box (-9) 13 2048) (.box (-9) 15 2048))),by decide +kernel⟩

private theorem cover01p107 : Certified face01.2 face01.1 (-3) 1 1024 :=
  ⟨(.split (.split (.box (-15) 1 4096) (.box (-15) 3 4096) (.box (-13) 1 4096) (.box (-13) 3 4096)) (.split (.box (-15) 5 4096) (.box (-15) 7 4096) (.box (-13) 5 4096) (.box (-13) 7 4096)) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.split (.box (-11) 5 4096) (.box (-11) 7 4096) (.box (-9) 5 4096) (.box (-9) 7 4096))),by decide +kernel⟩

private theorem cover01p108 : Certified face01.2 face01.1 (-3) 3 1024 :=
  ⟨(.split (.split (.box (-15) 9 4096) (.box (-15) 11 4096) (.box (-13) 9 4096) (.box (-13) 11 4096)) (.split (.box (-15) 13 4096) (.box (-15) 15 4096) (.box (-13) 13 4096) (.box (-13) 15 4096)) (.split (.box (-11) 9 4096) (.box (-11) 11 4096) (.box (-9) 9 4096) (.box (-9) 11 4096)) (.split (.box (-11) 13 4096) (.box (-11) 15 4096) (.box (-9) 13 4096) (.box (-9) 15 4096))),by decide +kernel⟩

private theorem cover01p109 : Certified face01.2 face01.1 (-1) 1 1024 :=
  ⟨(.split (.split (.box (-7) 1 4096) (.box (-7) 3 4096) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.box (-5) 5 4096) (.box (-5) 7 4096)) (.box (-1) 1 2048) (.box (-1) 3 2048)),by decide +kernel⟩

private theorem cover01p110 : Certified face01.2 face01.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.split (.box (-7) 13 4096) (.box (-7) 15 4096) (.box (-5) 13 4096) (.box (-5) 15 4096)) (.box (-1) 5 2048) (.box (-1) 7 2048)),by decide +kernel⟩

private theorem cover01d106 : Certified face01.2 face01.1 (-1) 1 512 :=
  merge (-1) 1 512 cover01p107 cover01p108 cover01p109 cover01p110

private theorem cover01p111 : Certified face01.2 face01.1 (-1) 3 512 :=
  ⟨(.split (.split (.split (.box (-15) 17 4096) (.box (-15) 19 4096) (.box (-13) 17 4096) (.box (-13) 19 4096)) (.box (-7) 11 2048) (.split (.box (-11) 17 4096) (.box (-11) 19 4096) (.box (-9) 17 4096) (.box (-9) 19 4096)) (.box (-5) 11 2048)) (.split (.box (-7) 13 2048) (.box (-7) 15 2048) (.box (-5) 13 2048) (.box (-5) 15 2048)) (.split (.split (.box (-7) 17 4096) (.box (-7) 19 4096) (.box (-5) 17 4096) (.box (-5) 19 4096)) (.box (-3) 11 2048) (.box (-1) 9 2048) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover01d103 : Certified face01.2 face01.1 (-1) 1 256 :=
  merge (-1) 1 256 cover01p104 cover01p105 cover01d106 cover01p111

private theorem cover01p112 : Certified face01.2 face01.1 (-1) 3 256 :=
  ⟨(.split (.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.split (.box (-11) 17 2048) (.box (-11) 19 2048) (.box (-9) 17 2048) (.box (-9) 19 2048)) (.box (-5) 11 1024)) (.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.split (.box (-3) 21 2048) (.box (-3) 23 2048) (.box (-1) 21 2048) (.box (-1) 23 2048))) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.split (.box (-3) 25 2048) (.box (-3) 27 2048) (.box (-1) 25 2048) (.box (-1) 27 2048)) (.split (.box (-3) 29 2048) (.box (-3) 31 2048) (.box (-1) 29 2048) (.box (-1) 31 2048)))),by decide +kernel⟩

private theorem cover01d100 : Certified face01.2 face01.1 (-1) 1 128 :=
  merge (-1) 1 128 cover01p101 cover01p102 cover01d103 cover01p112

private theorem cover01p113 : Certified face01.2 face01.1 (-1) 3 128 :=
  ⟨(.split (.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)) (.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)) (.split (.split (.box (-7) 17 1024) (.box (-7) 19 1024) (.box (-5) 17 1024) (.box (-5) 19 1024)) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.box (-1) 21 1024) (.box (-1) 23 1024))) (.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024)))),by decide +kernel⟩

private theorem cover01d97 : Certified face01.2 face01.1 (-1) 1 64 :=
  merge (-1) 1 64 cover01p98 cover01p99 cover01d100 cover01p113

private theorem cover01p114 : Certified face01.2 face01.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover01d94 : Certified face01.2 face01.1 (-1) 1 32 :=
  merge (-1) 1 32 cover01p95 cover01p96 cover01d97 cover01p114

private theorem cover01p115 : Certified face01.2 face01.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover01d91 : Certified face01.2 face01.1 (-1) 1 16 :=
  merge (-1) 1 16 cover01p92 cover01p93 cover01d94 cover01p115

private theorem cover01p116 : Certified face01.2 face01.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover01d88 : Certified face01.2 face01.1 (-1) 1 8 :=
  merge (-1) 1 8 cover01p89 cover01p90 cover01d91 cover01p116

private theorem cover01p117 : Certified face01.2 face01.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover01d85 : Certified face01.2 face01.1 (-1) 1 4 :=
  merge (-1) 1 4 cover01p86 cover01p87 cover01d88 cover01p117

private theorem cover01p118 : Certified face01.2 face01.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover01d82 : Certified face01.2 face01.1 (-1) 1 2 :=
  merge (-1) 1 2 cover01p83 cover01p84 cover01d85 cover01p118

private theorem cover01p120 : Certified face01.2 face01.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover01p122 : Certified face01.2 face01.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover01p124 : Certified face01.2 face01.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover01p126 : Certified face01.2 face01.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover01p127 : Certified face01.2 face01.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover01p128 : Certified face01.2 face01.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover01p129 : Certified face01.2 face01.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover01d125 : Certified face01.2 face01.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover01p126 cover01p127 cover01p128 cover01p129

private theorem cover01p130 : Certified face01.2 face01.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover01p131 : Certified face01.2 face01.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover01d123 : Certified face01.2 face01.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover01p124 cover01d125 cover01p130 cover01p131

private theorem cover01p132 : Certified face01.2 face01.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover01p133 : Certified face01.2 face01.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover01d121 : Certified face01.2 face01.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover01p122 cover01d123 cover01p132 cover01p133

private theorem cover01p134 : Certified face01.2 face01.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover01p135 : Certified face01.2 face01.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover01d119 : Certified face01.2 face01.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover01p120 cover01d121 cover01p134 cover01p135

private theorem cover01p144 : Certified face01.2 face01.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.box 1 5 2048) (.box 1 7 2048) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover01p145 : Certified face01.2 face01.1 1 3 512 :=
  ⟨(.split (.split (.box 1 9 2048) (.box 1 11 2048) (.box 3 9 2048) (.box 3 11 2048)) (.split (.box 1 13 2048) (.box 1 15 2048) (.box 3 13 2048) (.box 3 15 2048)) (.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)) (.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048))),by decide +kernel⟩

private theorem cover01p146 : Certified face01.2 face01.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover01p147 : Certified face01.2 face01.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover01d143 : Certified face01.2 face01.1 1 1 256 :=
  merge 1 1 256 cover01p144 cover01p145 cover01p146 cover01p147

private theorem cover01p149 : Certified face01.2 face01.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)) (.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover01p150 : Certified face01.2 face01.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover01p151 : Certified face01.2 face01.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover01p152 : Certified face01.2 face01.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover01d148 : Certified face01.2 face01.1 1 3 256 :=
  merge 1 3 256 cover01p149 cover01p150 cover01p151 cover01p152

private theorem cover01p153 : Certified face01.2 face01.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.box 5 3 512) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover01p154 : Certified face01.2 face01.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover01d142 : Certified face01.2 face01.1 1 1 128 :=
  merge 1 1 128 cover01d143 cover01d148 cover01p153 cover01p154

private theorem cover01p157 : Certified face01.2 face01.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover01p158 : Certified face01.2 face01.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover01p159 : Certified face01.2 face01.1 3 9 512 :=
  ⟨(.split (.box 5 17 1024) (.box 5 19 1024) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover01p160 : Certified face01.2 face01.1 3 11 512 :=
  ⟨(.split (.box 5 21 1024) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover01d156 : Certified face01.2 face01.1 1 5 256 :=
  merge 1 5 256 cover01p157 cover01p158 cover01p159 cover01p160

private theorem cover01p161 : Certified face01.2 face01.1 1 7 256 :=
  ⟨(.split (.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))) (.split (.box 1 29 1024) (.box 1 31 1024) (.box 3 29 1024) (.box 3 31 1024)) (.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)) (.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024))),by decide +kernel⟩

private theorem cover01p162 : Certified face01.2 face01.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover01p163 : Certified face01.2 face01.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover01d155 : Certified face01.2 face01.1 1 3 128 :=
  merge 1 3 128 cover01d156 cover01p161 cover01p162 cover01p163

private theorem cover01p164 : Certified face01.2 face01.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover01p165 : Certified face01.2 face01.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover01d141 : Certified face01.2 face01.1 1 1 64 :=
  merge 1 1 64 cover01d142 cover01d155 cover01p164 cover01p165

private theorem cover01p166 : Certified face01.2 face01.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover01p167 : Certified face01.2 face01.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover01p168 : Certified face01.2 face01.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover01d140 : Certified face01.2 face01.1 1 1 32 :=
  merge 1 1 32 cover01d141 cover01p166 cover01p167 cover01p168

private theorem cover01p169 : Certified face01.2 face01.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover01p170 : Certified face01.2 face01.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover01p171 : Certified face01.2 face01.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover01d139 : Certified face01.2 face01.1 1 1 16 :=
  merge 1 1 16 cover01d140 cover01p169 cover01p170 cover01p171

private theorem cover01p172 : Certified face01.2 face01.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover01p173 : Certified face01.2 face01.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover01p174 : Certified face01.2 face01.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover01d138 : Certified face01.2 face01.1 1 1 8 :=
  merge 1 1 8 cover01d139 cover01p172 cover01p173 cover01p174

private theorem cover01p175 : Certified face01.2 face01.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover01p176 : Certified face01.2 face01.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover01p177 : Certified face01.2 face01.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover01d137 : Certified face01.2 face01.1 1 1 4 :=
  merge 1 1 4 cover01d138 cover01p175 cover01p176 cover01p177

private theorem cover01p178 : Certified face01.2 face01.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover01p179 : Certified face01.2 face01.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover01p180 : Certified face01.2 face01.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover01d136 : Certified face01.2 face01.1 1 1 2 :=
  merge 1 1 2 cover01d137 cover01p178 cover01p179 cover01p180

private theorem cover01d0 : Certified face01.2 face01.1 0 0 1 :=
  merge 0 0 1 cover01d1 cover01d82 cover01d119 cover01d136

theorem cover01 : Certified face01.2 face01.1 0 0 1 := cover01d0

end Page.Affine.Box
