module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover27p2 : Certified face27.2 face27.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover27p3 : Certified face27.2 face27.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover27p4 : Certified face27.2 face27.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover27p6 : Certified face27.2 face27.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover27p7 : Certified face27.2 face27.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover27p8 : Certified face27.2 face27.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.box (-7) (-9) 32) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover27p10 : Certified face27.2 face27.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover27p12 : Certified face27.2 face27.1 (-7) (-3) 32 :=
  ⟨(.split (.split (.box (-31) (-15) 128) (.box (-31) (-13) 128) (.box (-29) (-15) 128) (.box (-29) (-13) 128)) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.split (.box (-27) (-15) 128) (.box (-27) (-13) 128) (.box (-25) (-15) 128) (.box (-25) (-13) 128)) (.split (.box (-27) (-11) 128) (.split (.box (-55) (-19) 256) (.box (-55) (-17) 256) (.box (-53) (-19) 256) (.box (-53) (-17) 256)) (.box (-25) (-11) 128) (.split (.box (-51) (-19) 256) (.box (-51) (-17) 256) (.box (-49) (-19) 256) (.box (-49) (-17) 256)))),by decide +kernel⟩

private theorem cover27p13 : Certified face27.2 face27.1 (-7) (-1) 32 :=
  ⟨(.split (.split (.box (-31) (-7) 128) (.box (-31) (-5) 128) (.box (-29) (-7) 128) (.box (-29) (-5) 128)) (.box (-15) (-1) 64) (.split (.split (.box (-55) (-15) 256) (.box (-55) (-13) 256) (.box (-53) (-15) 256) (.box (-53) (-13) 256)) (.box (-27) (-5) 128) (.split (.box (-51) (-15) 256) (.box (-51) (-13) 256) (.box (-49) (-15) 256) (.box (-49) (-13) 256)) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover27p14 : Certified face27.2 face27.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.split (.box (-47) (-19) 256) (.box (-47) (-17) 256) (.box (-45) (-19) 256) (.box (-45) (-17) 256)) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover27p16 : Certified face27.2 face27.1 (-11) (-3) 64 :=
  ⟨(.split (.split (.box (-47) (-15) 256) (.box (-47) (-13) 256) (.box (-45) (-15) 256) (.box (-45) (-13) 256)) (.split (.box (-47) (-11) 256) (.box (-47) (-9) 256) (.box (-45) (-11) 256) (.box (-45) (-9) 256)) (.split (.box (-43) (-15) 256) (.box (-43) (-13) 256) (.box (-41) (-15) 256) (.box (-41) (-13) 256)) (.split (.box (-43) (-11) 256) (.box (-43) (-9) 256) (.box (-41) (-11) 256) (.box (-41) (-9) 256))),by decide +kernel⟩

private theorem cover27p17 : Certified face27.2 face27.1 (-11) (-1) 64 :=
  ⟨(.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem cover27p18 : Certified face27.2 face27.1 (-9) (-3) 64 :=
  ⟨(.split (.split (.box (-39) (-15) 256) (.box (-39) (-13) 256) (.box (-37) (-15) 256) (.box (-37) (-13) 256)) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.split (.box (-35) (-15) 256) (.box (-35) (-13) 256) (.box (-33) (-15) 256) (.box (-33) (-13) 256)) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.split (.box (-67) (-23) 512) (.box (-67) (-21) 512) (.box (-65) (-23) 512) (.box (-65) (-21) 512)) (.box (-33) (-9) 256))),by decide +kernel⟩

private theorem cover27p19 : Certified face27.2 face27.1 (-9) (-1) 64 :=
  ⟨(.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128)),by decide +kernel⟩

private theorem cover27d15 : Certified face27.2 face27.1 (-5) (-1) 32 :=
  merge (-5) (-1) 32 cover27p16 cover27p17 cover27p18 cover27p19

private theorem cover27d11 : Certified face27.2 face27.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover27p12 cover27p13 cover27p14 cover27d15

private theorem cover27p20 : Certified face27.2 face27.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover27p22 : Certified face27.2 face27.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover27p24 : Certified face27.2 face27.1 (-7) (-3) 64 :=
  ⟨(.split (.split (.box (-31) (-15) 256) (.box (-31) (-13) 256) (.box (-29) (-15) 256) (.box (-29) (-13) 256)) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.split (.box (-55) (-19) 512) (.box (-55) (-17) 512) (.box (-53) (-19) 512) (.box (-53) (-17) 512)) (.box (-25) (-11) 256) (.split (.box (-51) (-19) 512) (.box (-51) (-17) 512) (.box (-49) (-19) 512) (.box (-49) (-17) 512)))),by decide +kernel⟩

private theorem cover27p25 : Certified face27.2 face27.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.split (.box (-51) (-15) 512) (.box (-51) (-13) 512) (.box (-49) (-15) 512) (.box (-49) (-13) 512)) (.box (-25) (-5) 256)) (.box (-13) (-1) 128)),by decide +kernel⟩

private theorem cover27p26 : Certified face27.2 face27.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.split (.box (-47) (-19) 512) (.box (-47) (-17) 512) (.box (-45) (-19) 512) (.box (-45) (-17) 512)) (.box (-21) (-11) 256) (.split (.box (-43) (-19) 512) (.box (-43) (-17) 512) (.box (-41) (-19) 512) (.box (-41) (-17) 512))) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover27p28 : Certified face27.2 face27.1 (-11) (-3) 128 :=
  ⟨(.split (.box (-23) (-7) 256) (.box (-23) (-5) 256) (.split (.box (-43) (-15) 512) (.box (-43) (-13) 512) (.box (-41) (-15) 512) (.box (-41) (-13) 512)) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover27p29 : Certified face27.2 face27.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover27p30 : Certified face27.2 face27.1 (-9) (-3) 128 :=
  ⟨(.split (.split (.box (-39) (-15) 512) (.box (-39) (-13) 512) (.box (-37) (-15) 512) (.box (-37) (-13) 512)) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.split (.box (-35) (-15) 512) (.box (-35) (-13) 512) (.box (-33) (-15) 512) (.box (-33) (-13) 512)) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem cover27p31 : Certified face27.2 face27.1 (-9) (-1) 128 :=
  ⟨(.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.box (-17) (-3) 256) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem cover27d27 : Certified face27.2 face27.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover27p28 cover27p29 cover27p30 cover27p31

private theorem cover27d23 : Certified face27.2 face27.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover27p24 cover27p25 cover27p26 cover27d27

private theorem cover27p32 : Certified face27.2 face27.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover27p34 : Certified face27.2 face27.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover27p36 : Certified face27.2 face27.1 (-7) (-3) 128 :=
  ⟨(.split (.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)) (.split (.box (-27) (-11) 512) (.box (-27) (-9) 512) (.box (-25) (-11) 512) (.split (.box (-51) (-19) 1024) (.box (-51) (-17) 1024) (.box (-49) (-19) 1024) (.box (-49) (-17) 1024)))),by decide +kernel⟩

private theorem cover27p37 : Certified face27.2 face27.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.box (-15) (-1) 256) (.split (.box (-27) (-7) 512) (.box (-27) (-5) 512) (.box (-25) (-7) 512) (.box (-25) (-5) 512)) (.box (-13) (-1) 256)),by decide +kernel⟩

private theorem cover27p38 : Certified face27.2 face27.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.split (.box (-47) (-19) 1024) (.box (-47) (-17) 1024) (.box (-45) (-19) 1024) (.box (-45) (-17) 1024)) (.box (-21) (-11) 512) (.split (.box (-43) (-19) 1024) (.box (-43) (-17) 1024) (.box (-41) (-19) 1024) (.box (-41) (-17) 1024))) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.split (.box (-39) (-19) 1024) (.box (-39) (-17) 1024) (.box (-37) (-19) 1024) (.box (-37) (-17) 1024)) (.box (-17) (-11) 512) (.split (.box (-35) (-19) 1024) (.box (-35) (-17) 1024) (.box (-33) (-19) 1024) (.box (-33) (-17) 1024)))),by decide +kernel⟩

private theorem cover27p39 : Certified face27.2 face27.1 (-5) (-1) 128 :=
  ⟨(.split (.split (.split (.box (-47) (-15) 1024) (.box (-47) (-13) 1024) (.box (-45) (-15) 1024) (.box (-45) (-13) 1024)) (.box (-23) (-5) 512) (.split (.box (-43) (-15) 1024) (.box (-43) (-13) 1024) (.box (-41) (-15) 1024) (.box (-41) (-13) 1024)) (.box (-21) (-5) 512)) (.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)) (.split (.split (.box (-39) (-15) 1024) (.box (-39) (-13) 1024) (.box (-37) (-15) 1024) (.box (-37) (-13) 1024)) (.box (-19) (-5) 512) (.split (.box (-35) (-15) 1024) (.box (-35) (-13) 1024) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)) (.split (.box (-35) (-11) 1024) (.box (-35) (-9) 1024) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))) (.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512))),by decide +kernel⟩

private theorem cover27d35 : Certified face27.2 face27.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover27p36 cover27p37 cover27p38 cover27p39

private theorem cover27p40 : Certified face27.2 face27.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover27p42 : Certified face27.2 face27.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover27p44 : Certified face27.2 face27.1 (-7) (-3) 256 :=
  ⟨(.split (.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.split (.box (-59) (-27) 2048) (.box (-59) (-25) 2048) (.box (-57) (-27) 2048) (.box (-57) (-25) 2048))) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.split (.box (-55) (-27) 2048) (.box (-55) (-25) 2048) (.box (-53) (-27) 2048) (.box (-53) (-25) 2048)) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.split (.box (-51) (-23) 2048) (.box (-51) (-21) 2048) (.box (-49) (-23) 2048) (.box (-49) (-21) 2048)) (.split (.box (-51) (-19) 2048) (.box (-51) (-17) 2048) (.box (-49) (-19) 2048) (.box (-49) (-17) 2048)))),by decide +kernel⟩

private theorem cover27p45 : Certified face27.2 face27.1 (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.box (-25) (-7) 1024) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover27p47 : Certified face27.2 face27.1 (-11) (-7) 512 :=
  ⟨(.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)),by decide +kernel⟩

private theorem cover27p48 : Certified face27.2 face27.1 (-11) (-5) 512 :=
  ⟨(.split (.split (.box (-47) (-23) 2048) (.box (-47) (-21) 2048) (.box (-45) (-23) 2048) (.box (-45) (-21) 2048)) (.split (.box (-47) (-19) 2048) (.box (-47) (-17) 2048) (.box (-45) (-19) 2048) (.box (-45) (-17) 2048)) (.split (.box (-43) (-23) 2048) (.box (-43) (-21) 2048) (.box (-41) (-23) 2048) (.box (-41) (-21) 2048)) (.split (.box (-43) (-19) 2048) (.box (-43) (-17) 2048) (.box (-41) (-19) 2048) (.box (-41) (-17) 2048))),by decide +kernel⟩

private theorem cover27p49 : Certified face27.2 face27.1 (-9) (-7) 512 :=
  ⟨(.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)),by decide +kernel⟩

private theorem cover27p50 : Certified face27.2 face27.1 (-9) (-5) 512 :=
  ⟨(.split (.split (.box (-39) (-23) 2048) (.box (-39) (-21) 2048) (.box (-37) (-23) 2048) (.box (-37) (-21) 2048)) (.split (.box (-39) (-19) 2048) (.box (-39) (-17) 2048) (.box (-37) (-19) 2048) (.box (-37) (-17) 2048)) (.box (-17) (-11) 1024) (.split (.box (-35) (-19) 2048) (.box (-35) (-17) 2048) (.box (-33) (-19) 2048) (.box (-33) (-17) 2048))),by decide +kernel⟩

private theorem cover27d46 : Certified face27.2 face27.1 (-5) (-3) 256 :=
  merge (-5) (-3) 256 cover27p47 cover27p48 cover27p49 cover27p50

private theorem cover27p51 : Certified face27.2 face27.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.split (.box (-39) (-15) 2048) (.box (-39) (-13) 2048) (.box (-37) (-15) 2048) (.box (-37) (-13) 2048)) (.box (-19) (-5) 1024) (.split (.box (-35) (-15) 2048) (.box (-35) (-13) 2048) (.box (-33) (-15) 2048) (.box (-33) (-13) 2048)) (.box (-17) (-5) 1024)) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem cover27d43 : Certified face27.2 face27.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover27p44 cover27p45 cover27d46 cover27p51

private theorem cover27p52 : Certified face27.2 face27.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover27p54 : Certified face27.2 face27.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.split (.box (-31) (-19) 2048) (.box (-31) (-17) 2048) (.box (-29) (-19) 2048) (.box (-29) (-17) 2048)) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover27p56 : Certified face27.2 face27.1 (-7) (-3) 512 :=
  ⟨(.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.split (.box (-27) (-15) 2048) (.box (-27) (-13) 2048) (.box (-25) (-15) 2048) (.box (-25) (-13) 2048)) (.split (.box (-27) (-11) 2048) (.box (-27) (-9) 2048) (.box (-25) (-11) 2048) (.box (-25) (-9) 2048))),by decide +kernel⟩

private theorem cover27p57 : Certified face27.2 face27.1 (-7) (-1) 512 :=
  ⟨(.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)),by decide +kernel⟩

private theorem cover27p58 : Certified face27.2 face27.1 (-5) (-3) 512 :=
  ⟨(.split (.box (-11) (-7) 1024) (.split (.box (-23) (-11) 2048) (.box (-23) (-9) 2048) (.box (-21) (-11) 2048) (.box (-21) (-9) 2048)) (.box (-9) (-7) 1024) (.split (.box (-19) (-11) 2048) (.box (-19) (-9) 2048) (.box (-17) (-11) 2048) (.box (-17) (-9) 2048))),by decide +kernel⟩

private theorem cover27p59 : Certified face27.2 face27.1 (-5) (-1) 512 :=
  ⟨(.split (.split (.box (-23) (-7) 2048) (.box (-23) (-5) 2048) (.box (-21) (-7) 2048) (.box (-21) (-5) 2048)) (.box (-11) (-1) 1024) (.split (.box (-19) (-7) 2048) (.box (-19) (-5) 2048) (.box (-17) (-7) 2048) (.box (-17) (-5) 2048)) (.split (.box (-19) (-3) 2048) (.box (-19) (-1) 2048) (.box (-17) (-3) 2048) (.box (-17) (-1) 2048))),by decide +kernel⟩

private theorem cover27d55 : Certified face27.2 face27.1 (-3) (-1) 256 :=
  merge (-3) (-1) 256 cover27p56 cover27p57 cover27p58 cover27p59

private theorem cover27p60 : Certified face27.2 face27.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover27p62 : Certified face27.2 face27.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.split (.box (-15) (-11) 2048) (.box (-15) (-9) 2048) (.box (-13) (-11) 2048) (.box (-13) (-9) 2048)) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover27p64 : Certified face27.2 face27.1 (-7) (-3) 1024 :=
  ⟨(.split (.box (-15) (-7) 2048) (.box (-15) (-5) 2048) (.box (-13) (-7) 2048) (.split (.box (-27) (-11) 4096) (.box (-27) (-9) 4096) (.box (-25) (-11) 4096) (.box (-25) (-9) 4096))),by decide +kernel⟩

private theorem cover27p65 : Certified face27.2 face27.1 (-7) (-1) 1024 :=
  ⟨(.split (.box (-15) (-3) 2048) (.box (-15) (-1) 2048) (.split (.box (-27) (-7) 4096) (.box (-27) (-5) 4096) (.box (-25) (-7) 4096) (.box (-25) (-5) 4096)) (.box (-13) (-1) 2048)),by decide +kernel⟩

private theorem cover27p66 : Certified face27.2 face27.1 (-5) (-3) 1024 :=
  ⟨(.split (.box (-11) (-7) 2048) (.split (.box (-23) (-11) 4096) (.box (-23) (-9) 4096) (.box (-21) (-11) 4096) (.box (-21) (-9) 4096)) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.split (.box (-39) (-19) 8192) (.box (-39) (-17) 8192) (.box (-37) (-19) 8192) (.box (-37) (-17) 8192)) (.box (-17) (-11) 4096) (.split (.box (-35) (-19) 8192) (.box (-35) (-17) 8192) (.box (-33) (-19) 8192) (.box (-33) (-17) 8192)))),by decide +kernel⟩

private theorem cover27p68 : Certified face27.2 face27.1 (-11) (-3) 2048 :=
  ⟨(.split (.box (-23) (-7) 4096) (.box (-23) (-5) 4096) (.box (-21) (-7) 4096) (.box (-21) (-5) 4096)),by decide +kernel⟩

private theorem cover27p69 : Certified face27.2 face27.1 (-11) (-1) 2048 :=
  ⟨(.split (.box (-23) (-3) 4096) (.box (-23) (-1) 4096) (.box (-21) (-3) 4096) (.box (-21) (-1) 4096)),by decide +kernel⟩

private theorem cover27p71 : Certified face27.2 face27.1 (-19) (-7) 4096 :=
  ⟨(.split (.box (-39) (-15) 8192) (.box (-39) (-13) 8192) (.box (-37) (-15) 8192) (.box (-37) (-13) 8192)),by decide +kernel⟩

private theorem cover27p72 : Certified face27.2 face27.1 (-19) (-5) 4096 :=
  ⟨(.split (.box (-39) (-11) 8192) (.box (-39) (-9) 8192) (.box (-37) (-11) 8192) (.box (-37) (-9) 8192)),by decide +kernel⟩

private theorem cover27p73 : Certified face27.2 face27.1 (-17) (-7) 4096 :=
  ⟨(.split (.split (.box (-71) (-31) 16384) (.box (-71) (-29) 16384) (.box (-69) (-31) 16384) (.box (-69) (-29) 16384)) (.split (.box (-71) (-27) 16384) (.box (-71) (-25) 16384) (.box (-69) (-27) 16384) (.box (-69) (-25) 16384)) (.split (.box (-67) (-31) 16384) (.box (-67) (-29) 16384) (.box (-65) (-31) 16384) (.box (-65) (-29) 16384)) (.split (.split (.box (-135) (-55) 32768) (.box (-135) (-53) 32768) (.box (-133) (-55) 32768) (.box (-133) (-53) 32768)) (.split (.box (-135) (-51) 32768) (.box (-135) (-49) 32768) (.box (-133) (-51) 32768) (.box (-133) (-49) 32768)) (.split (.box (-131) (-55) 32768) (.box (-131) (-53) 32768) (.box (-129) (-55) 32768) (.box (-129) (-53) 32768)) (.split (.box (-131) (-51) 32768) (.box (-131) (-49) 32768) (.box (-129) (-51) 32768) (.split (.box (-259) (-99) 65536) (.box (-259) (-97) 65536) (.box (-257) (-99) 65536) (.box (-257) (-97) 65536))))),by decide +kernel⟩

private theorem cover27p74 : Certified face27.2 face27.1 (-17) (-5) 4096 :=
  ⟨(.split (.box (-35) (-11) 8192) (.box (-35) (-9) 8192) (.split (.box (-67) (-23) 16384) (.box (-67) (-21) 16384) (.split (.box (-131) (-47) 32768) (.box (-131) (-45) 32768) (.box (-129) (-47) 32768) (.box (-129) (-45) 32768)) (.box (-65) (-21) 16384)) (.box (-33) (-9) 8192)),by decide +kernel⟩

private theorem cover27d70 : Certified face27.2 face27.1 (-9) (-3) 2048 :=
  merge (-9) (-3) 2048 cover27p71 cover27p72 cover27p73 cover27p74

private theorem cover27p75 : Certified face27.2 face27.1 (-9) (-1) 2048 :=
  ⟨(.split (.box (-19) (-3) 4096) (.box (-19) (-1) 4096) (.split (.box (-35) (-7) 8192) (.box (-35) (-5) 8192) (.box (-33) (-7) 8192) (.box (-33) (-5) 8192)) (.box (-17) (-1) 4096)),by decide +kernel⟩

private theorem cover27d67 : Certified face27.2 face27.1 (-5) (-1) 1024 :=
  merge (-5) (-1) 1024 cover27p68 cover27p69 cover27d70 cover27p75

private theorem cover27d63 : Certified face27.2 face27.1 (-3) (-1) 512 :=
  merge (-3) (-1) 512 cover27p64 cover27p65 cover27p66 cover27d67

private theorem cover27p76 : Certified face27.2 face27.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover27p78 : Certified face27.2 face27.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover27p80 : Certified face27.2 face27.1 (-7) (-3) 2048 :=
  ⟨(.split (.split (.box (-31) (-15) 8192) (.split (.box (-63) (-27) 16384) (.split (.box (-127) (-51) 32768) (.box (-127) (-49) 32768) (.box (-125) (-51) 32768) (.box (-125) (-49) 32768)) (.box (-61) (-27) 16384) (.box (-61) (-25) 16384)) (.box (-29) (-15) 8192) (.box (-29) (-13) 8192)) (.split (.split (.split (.box (-127) (-47) 32768) (.box (-127) (-45) 32768) (.box (-125) (-47) 32768) (.box (-125) (-45) 32768)) (.box (-63) (-21) 16384) (.box (-61) (-23) 16384) (.box (-61) (-21) 16384)) (.split (.box (-63) (-19) 16384) (.box (-63) (-17) 16384) (.box (-61) (-19) 16384) (.box (-61) (-17) 16384)) (.box (-29) (-11) 8192) (.split (.box (-59) (-19) 16384) (.box (-59) (-17) 16384) (.box (-57) (-19) 16384) (.box (-57) (-17) 16384))) (.box (-13) (-7) 4096) (.split (.box (-27) (-11) 8192) (.box (-27) (-9) 8192) (.box (-25) (-11) 8192) (.box (-25) (-9) 8192))),by decide +kernel⟩

private theorem cover27p81 : Certified face27.2 face27.1 (-7) (-1) 2048 :=
  ⟨(.split (.split (.box (-31) (-7) 8192) (.box (-31) (-5) 8192) (.box (-29) (-7) 8192) (.box (-29) (-5) 8192)) (.split (.box (-31) (-3) 8192) (.box (-31) (-1) 8192) (.box (-29) (-3) 8192) (.box (-29) (-1) 8192)) (.split (.box (-27) (-7) 8192) (.box (-27) (-5) 8192) (.box (-25) (-7) 8192) (.box (-25) (-5) 8192)) (.split (.box (-27) (-3) 8192) (.box (-27) (-1) 8192) (.box (-25) (-3) 8192) (.box (-25) (-1) 8192))),by decide +kernel⟩

private theorem cover27p82 : Certified face27.2 face27.1 (-5) (-3) 2048 :=
  ⟨(.split (.box (-11) (-7) 4096) (.box (-11) (-5) 4096) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)),by decide +kernel⟩

private theorem cover27p83 : Certified face27.2 face27.1 (-5) (-1) 2048 :=
  ⟨(.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.box (-9) (-3) 4096) (.box (-9) (-1) 4096)),by decide +kernel⟩

private theorem cover27d79 : Certified face27.2 face27.1 (-3) (-1) 1024 :=
  merge (-3) (-1) 1024 cover27p80 cover27p81 cover27p82 cover27p83

private theorem cover27p84 : Certified face27.2 face27.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover27p85 : Certified face27.2 face27.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover27d77 : Certified face27.2 face27.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover27p78 cover27d79 cover27p84 cover27p85

private theorem cover27d61 : Certified face27.2 face27.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover27p62 cover27d63 cover27p76 cover27d77

private theorem cover27d53 : Certified face27.2 face27.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover27p54 cover27d55 cover27p60 cover27d61

private theorem cover27d41 : Certified face27.2 face27.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover27p42 cover27d43 cover27p52 cover27d53

private theorem cover27d33 : Certified face27.2 face27.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover27p34 cover27d35 cover27p40 cover27d41

private theorem cover27d21 : Certified face27.2 face27.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover27p22 cover27d23 cover27p32 cover27d33

private theorem cover27d9 : Certified face27.2 face27.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover27p10 cover27d11 cover27p20 cover27d21

private theorem cover27d5 : Certified face27.2 face27.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover27p6 cover27p7 cover27p8 cover27d9

private theorem cover27d1 : Certified face27.2 face27.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover27p2 cover27p3 cover27p4 cover27d5

private theorem cover27p87 : Certified face27.2 face27.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover27p88 : Certified face27.2 face27.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover27p90 : Certified face27.2 face27.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.box (-9) 1 32) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover27p91 : Certified face27.2 face27.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover27p93 : Certified face27.2 face27.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover27p94 : Certified face27.2 face27.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover27p96 : Certified face27.2 face27.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.split (.box (-27) 5 256) (.box (-27) 7 256) (.box (-25) 5 256) (.box (-25) 7 256))) (.box (-7) 3 64) (.split (.box (-11) 1 128) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover27p97 : Certified face27.2 face27.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover27p99 : Certified face27.2 face27.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.split (.box (-31) 13 512) (.box (-31) 15 512) (.box (-29) 13 512) (.box (-29) 15 512)) (.box (-13) 5 256) (.split (.box (-27) 13 512) (.box (-27) 15 512) (.box (-25) 13 512) (.box (-25) 15 512))) (.split (.box (-11) 1 256) (.box (-11) 3 256) (.box (-9) 1 256) (.box (-9) 3 256)) (.split (.box (-11) 5 256) (.box (-11) 7 256) (.box (-9) 5 256) (.box (-9) 7 256))),by decide +kernel⟩

private theorem cover27p100 : Certified face27.2 face27.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover27p102 : Certified face27.2 face27.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.box (-7) 3 256) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512))),by decide +kernel⟩

private theorem cover27p103 : Certified face27.2 face27.1 (-3) 3 128 :=
  ⟨(.split (.box (-7) 5 256) (.box (-7) 7 256) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover27p105 : Certified face27.2 face27.1 (-3) 1 256 :=
  ⟨(.split (.split (.box (-15) 1 1024) (.box (-15) 3 1024) (.box (-13) 1 1024) (.box (-13) 3 1024)) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover27p106 : Certified face27.2 face27.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.split (.box (-11) 9 1024) (.box (-11) 11 1024) (.box (-9) 9 1024) (.box (-9) 11 1024)) (.split (.box (-11) 13 1024) (.box (-11) 15 1024) (.box (-9) 13 1024) (.box (-9) 15 1024))),by decide +kernel⟩

private theorem cover27p108 : Certified face27.2 face27.1 (-3) 1 512 :=
  ⟨(.split (.split (.box (-15) 1 2048) (.box (-15) 3 2048) (.box (-13) 1 2048) (.box (-13) 3 2048)) (.split (.box (-15) 5 2048) (.box (-15) 7 2048) (.box (-13) 5 2048) (.box (-13) 7 2048)) (.split (.box (-11) 1 2048) (.box (-11) 3 2048) (.split (.box (-19) 1 4096) (.box (-19) 3 4096) (.box (-17) 1 4096) (.box (-17) 3 4096)) (.split (.box (-19) 5 4096) (.box (-19) 7 4096) (.box (-17) 5 4096) (.box (-17) 7 4096))) (.split (.box (-11) 5 2048) (.box (-11) 7 2048) (.split (.box (-19) 9 4096) (.box (-19) 11 4096) (.box (-17) 9 4096) (.box (-17) 11 4096)) (.box (-9) 7 2048))),by decide +kernel⟩

private theorem cover27p109 : Certified face27.2 face27.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.split (.box (-11) 9 2048) (.box (-11) 11 2048) (.box (-9) 9 2048) (.box (-9) 11 2048)) (.split (.box (-11) 13 2048) (.box (-11) 15 2048) (.box (-9) 13 2048) (.box (-9) 15 2048))),by decide +kernel⟩

private theorem cover27p112 : Certified face27.2 face27.1 (-7) 1 2048 :=
  ⟨(.split (.split (.box (-31) 1 8192) (.box (-31) 3 8192) (.box (-29) 1 8192) (.box (-29) 3 8192)) (.split (.box (-31) 5 8192) (.box (-31) 7 8192) (.box (-29) 5 8192) (.box (-29) 7 8192)) (.split (.box (-27) 1 8192) (.box (-27) 3 8192) (.box (-25) 1 8192) (.box (-25) 3 8192)) (.split (.box (-27) 5 8192) (.box (-27) 7 8192) (.box (-25) 5 8192) (.box (-25) 7 8192))),by decide +kernel⟩

private theorem cover27p114 : Certified face27.2 face27.1 (-15) 5 4096 :=
  ⟨(.split (.box (-31) 9 8192) (.box (-31) 11 8192) (.box (-29) 9 8192) (.box (-29) 11 8192)),by decide +kernel⟩

private theorem cover27p115 : Certified face27.2 face27.1 (-15) 7 4096 :=
  ⟨(.split (.box (-31) 13 8192) (.box (-31) 15 8192) (.box (-29) 13 8192) (.box (-29) 15 8192)),by decide +kernel⟩

private theorem cover27p116 : Certified face27.2 face27.1 (-13) 5 4096 :=
  ⟨(.split (.split (.box (-55) 17 16384) (.box (-55) 19 16384) (.box (-53) 17 16384) (.box (-53) 19 16384)) (.split (.box (-55) 21 16384) (.box (-55) 23 16384) (.box (-53) 21 16384) (.box (-53) 23 16384)) (.split (.box (-51) 17 16384) (.box (-51) 19 16384) (.box (-49) 17 16384) (.box (-49) 19 16384)) (.split (.box (-51) 21 16384) (.box (-51) 23 16384) (.box (-49) 21 16384) (.box (-49) 23 16384))),by decide +kernel⟩

private theorem cover27p118 : Certified face27.2 face27.1 (-27) 13 8192 :=
  ⟨(.split (.box (-55) 25 16384) (.box (-55) 27 16384) (.box (-53) 25 16384) (.box (-53) 27 16384)),by decide +kernel⟩

private theorem cover27p119 : Certified face27.2 face27.1 (-27) 15 8192 :=
  ⟨(.split (.box (-55) 29 16384) (.box (-55) 31 16384) (.split (.box (-107) 57 32768) (.box (-107) 59 32768) (.box (-105) 57 32768) (.box (-105) 59 32768)) (.box (-53) 31 16384)),by decide +kernel⟩

private theorem cover27p120 : Certified face27.2 face27.1 (-25) 13 8192 :=
  ⟨(.split (.box (-51) 25 16384) (.split (.box (-103) 53 32768) (.box (-103) 55 32768) (.box (-101) 53 32768) (.box (-101) 55 32768)) (.box (-49) 25 16384) (.split (.box (-99) 53 32768) (.box (-99) 55 32768) (.box (-97) 53 32768) (.box (-97) 55 32768))),by decide +kernel⟩

private theorem cover27p122 : Certified face27.2 face27.1 (-51) 29 16384 :=
  ⟨(.split (.box (-103) 57 32768) (.split (.box (-207) 117 65536) (.box (-207) 119 65536) (.box (-205) 117 65536) (.box (-205) 119 65536)) (.box (-101) 57 32768) (.box (-101) 59 32768)),by decide +kernel⟩

private theorem cover27p123 : Certified face27.2 face27.1 (-51) 31 16384 :=
  ⟨(.split (.split (.box (-207) 121 65536) (.box (-207) 123 65536) (.box (-205) 121 65536) (.box (-205) 123 65536)) (.split (.box (-207) 125 65536) (.box (-207) 127 65536) (.box (-205) 125 65536) (.box (-205) 127 65536)) (.split (.box (-203) 121 65536) (.box (-203) 123 65536) (.box (-201) 121 65536) (.box (-201) 123 65536)) (.split (.box (-203) 125 65536) (.split (.box (-407) 253 131072) (.box (-407) 255 131072) (.box (-405) 253 131072) (.box (-405) 255 131072)) (.box (-201) 125 65536) (.box (-201) 127 65536))),by decide +kernel⟩

private theorem cover27p124 : Certified face27.2 face27.1 (-49) 29 16384 :=
  ⟨(.split (.box (-99) 57 32768) (.box (-99) 59 32768) (.box (-97) 57 32768) (.box (-97) 59 32768)),by decide +kernel⟩

private theorem cover27p125 : Certified face27.2 face27.1 (-49) 31 16384 :=
  ⟨(.split (.box (-99) 61 32768) (.split (.box (-199) 125 65536) (.box (-199) 127 65536) (.box (-197) 125 65536) (.box (-197) 127 65536)) (.box (-97) 61 32768) (.box (-97) 63 32768)),by decide +kernel⟩

private theorem cover27d121 : Certified face27.2 face27.1 (-25) 15 8192 :=
  merge (-25) 15 8192 cover27p122 cover27p123 cover27p124 cover27p125

private theorem cover27d117 : Certified face27.2 face27.1 (-13) 7 4096 :=
  merge (-13) 7 4096 cover27p118 cover27p119 cover27p120 cover27d121

private theorem cover27d113 : Certified face27.2 face27.1 (-7) 3 2048 :=
  merge (-7) 3 2048 cover27p114 cover27p115 cover27p116 cover27d117

private theorem cover27p126 : Certified face27.2 face27.1 (-5) 1 2048 :=
  ⟨(.split (.split (.box (-23) 1 8192) (.box (-23) 3 8192) (.box (-21) 1 8192) (.box (-21) 3 8192)) (.split (.box (-23) 5 8192) (.box (-23) 7 8192) (.box (-21) 5 8192) (.box (-21) 7 8192)) (.box (-9) 1 4096) (.box (-9) 3 4096)),by decide +kernel⟩

private theorem cover27p127 : Certified face27.2 face27.1 (-5) 3 2048 :=
  ⟨(.split (.split (.box (-23) 9 8192) (.box (-23) 11 8192) (.box (-21) 9 8192) (.box (-21) 11 8192)) (.split (.split (.box (-47) 25 16384) (.box (-47) 27 16384) (.box (-45) 25 16384) (.box (-45) 27 16384)) (.split (.box (-47) 29 16384) (.box (-47) 31 16384) (.box (-45) 29 16384) (.box (-45) 31 16384)) (.box (-21) 13 8192) (.box (-21) 15 8192)) (.box (-9) 5 4096) (.box (-9) 7 4096)),by decide +kernel⟩

private theorem cover27d111 : Certified face27.2 face27.1 (-3) 1 1024 :=
  merge (-3) 1 1024 cover27p112 cover27d113 cover27p126 cover27p127

private theorem cover27p130 : Certified face27.2 face27.1 (-15) 9 4096 :=
  ⟨(.split (.box (-31) 17 8192) (.box (-31) 19 8192) (.box (-29) 17 8192) (.box (-29) 19 8192)),by decide +kernel⟩

private theorem cover27p131 : Certified face27.2 face27.1 (-15) 11 4096 :=
  ⟨(.box (-15) 11 4096),by decide +kernel⟩

private theorem cover27p133 : Certified face27.2 face27.1 (-27) 17 8192 :=
  ⟨(.split (.box (-55) 33 16384) (.box (-55) 35 16384) (.box (-53) 33 16384) (.box (-53) 35 16384)),by decide +kernel⟩

private theorem cover27p134 : Certified face27.2 face27.1 (-27) 19 8192 :=
  ⟨(.split (.box (-55) 37 16384) (.box (-55) 39 16384) (.box (-53) 37 16384) (.box (-53) 39 16384)),by decide +kernel⟩

private theorem cover27p136 : Certified face27.2 face27.1 (-51) 33 16384 :=
  ⟨(.split (.split (.box (-207) 129 65536) (.box (-207) 131 65536) (.box (-205) 129 65536) (.box (-205) 131 65536)) (.box (-103) 67 32768) (.split (.split (.box (-407) 257 131072) (.box (-407) 259 131072) (.box (-405) 257 131072) (.box (-405) 259 131072)) (.box (-203) 131 65536) (.split (.box (-403) 257 131072) (.box (-403) 259 131072) (.box (-401) 257 131072) (.box (-401) 259 131072)) (.split (.box (-403) 261 131072) (.box (-403) 263 131072) (.box (-401) 261 131072) (.box (-401) 263 131072))) (.split (.box (-203) 133 65536) (.box (-203) 135 65536) (.box (-201) 133 65536) (.box (-201) 135 65536))),by decide +kernel⟩

private theorem cover27p137 : Certified face27.2 face27.1 (-51) 35 16384 :=
  ⟨(.split (.box (-103) 69 32768) (.box (-103) 71 32768) (.split (.box (-203) 137 65536) (.box (-203) 139 65536) (.box (-201) 137 65536) (.box (-201) 139 65536)) (.box (-101) 71 32768)),by decide +kernel⟩

private theorem cover27p138 : Certified face27.2 face27.1 (-49) 33 16384 :=
  ⟨(.split (.split (.box (-199) 129 65536) (.box (-199) 131 65536) (.box (-197) 129 65536) (.box (-197) 131 65536)) (.split (.box (-199) 133 65536) (.box (-199) 135 65536) (.box (-197) 133 65536) (.box (-197) 135 65536)) (.box (-97) 65 32768) (.box (-97) 67 32768)),by decide +kernel⟩

private theorem cover27p139 : Certified face27.2 face27.1 (-49) 35 16384 :=
  ⟨(.split (.split (.box (-199) 137 65536) (.box (-199) 139 65536) (.box (-197) 137 65536) (.box (-197) 139 65536)) (.split (.box (-199) 141 65536) (.box (-199) 143 65536) (.box (-197) 141 65536) (.box (-197) 143 65536)) (.box (-97) 69 32768) (.box (-97) 71 32768)),by decide +kernel⟩

private theorem cover27d135 : Certified face27.2 face27.1 (-25) 17 8192 :=
  merge (-25) 17 8192 cover27p136 cover27p137 cover27p138 cover27p139

private theorem cover27p140 : Certified face27.2 face27.1 (-25) 19 8192 :=
  ⟨(.split (.split (.box (-103) 73 32768) (.box (-103) 75 32768) (.box (-101) 73 32768) (.box (-101) 75 32768)) (.box (-51) 39 16384) (.split (.box (-99) 73 32768) (.box (-99) 75 32768) (.box (-97) 73 32768) (.box (-97) 75 32768)) (.split (.box (-99) 77 32768) (.box (-99) 79 32768) (.box (-97) 77 32768) (.box (-97) 79 32768))),by decide +kernel⟩

private theorem cover27d132 : Certified face27.2 face27.1 (-13) 9 4096 :=
  merge (-13) 9 4096 cover27p133 cover27p134 cover27d135 cover27p140

private theorem cover27p141 : Certified face27.2 face27.1 (-13) 11 4096 :=
  ⟨(.split (.box (-27) 21 8192) (.box (-27) 23 8192) (.split (.box (-51) 41 16384) (.box (-51) 43 16384) (.box (-49) 41 16384) (.box (-49) 43 16384)) (.box (-25) 23 8192)),by decide +kernel⟩

private theorem cover27d129 : Certified face27.2 face27.1 (-7) 5 2048 :=
  merge (-7) 5 2048 cover27p130 cover27p131 cover27d132 cover27p141

private theorem cover27p142 : Certified face27.2 face27.1 (-7) 7 2048 :=
  ⟨(.split (.box (-15) 13 4096) (.box (-15) 15 4096) (.split (.box (-27) 25 8192) (.box (-27) 27 8192) (.box (-25) 25 8192) (.box (-25) 27 8192)) (.box (-13) 15 4096)),by decide +kernel⟩

private theorem cover27p143 : Certified face27.2 face27.1 (-5) 5 2048 :=
  ⟨(.split (.split (.split (.box (-47) 33 16384) (.box (-47) 35 16384) (.box (-45) 33 16384) (.box (-45) 35 16384)) (.split (.box (-47) 37 16384) (.box (-47) 39 16384) (.box (-45) 37 16384) (.box (-45) 39 16384)) (.box (-21) 17 8192) (.box (-21) 19 8192)) (.split (.split (.box (-47) 41 16384) (.box (-47) 43 16384) (.box (-45) 41 16384) (.box (-45) 43 16384)) (.split (.box (-47) 45 16384) (.box (-47) 47 16384) (.box (-45) 45 16384) (.box (-45) 47 16384)) (.box (-21) 21 8192) (.box (-21) 23 8192)) (.box (-9) 9 4096) (.box (-9) 11 4096)),by decide +kernel⟩

private theorem cover27p144 : Certified face27.2 face27.1 (-5) 7 2048 :=
  ⟨(.split (.split (.box (-23) 25 8192) (.box (-23) 27 8192) (.box (-21) 25 8192) (.box (-21) 27 8192)) (.split (.box (-23) 29 8192) (.box (-23) 31 8192) (.box (-21) 29 8192) (.box (-21) 31 8192)) (.box (-9) 13 4096) (.box (-9) 15 4096)),by decide +kernel⟩

private theorem cover27d128 : Certified face27.2 face27.1 (-3) 3 1024 :=
  merge (-3) 3 1024 cover27d129 cover27p142 cover27p143 cover27p144

private theorem cover27p145 : Certified face27.2 face27.1 (-1) 1 1024 :=
  ⟨(.split (.split (.box (-7) 1 4096) (.box (-7) 3 4096) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.box (-5) 5 4096) (.box (-5) 7 4096)) (.box (-1) 1 2048) (.split (.box (-3) 5 4096) (.box (-3) 7 4096) (.box (-1) 5 4096) (.box (-1) 7 4096))),by decide +kernel⟩

private theorem cover27p146 : Certified face27.2 face27.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.split (.box (-7) 13 4096) (.box (-7) 15 4096) (.box (-5) 13 4096) (.box (-5) 15 4096)) (.split (.box (-3) 9 4096) (.box (-3) 11 4096) (.box (-1) 9 4096) (.box (-1) 11 4096)) (.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.box (-1) 13 4096) (.box (-1) 15 4096))),by decide +kernel⟩

private theorem cover27d110 : Certified face27.2 face27.1 (-1) 1 512 :=
  merge (-1) 1 512 cover27d111 cover27d128 cover27p145 cover27p146

private theorem cover27p147 : Certified face27.2 face27.1 (-1) 3 512 :=
  ⟨(.split (.split (.split (.box (-15) 17 4096) (.box (-15) 19 4096) (.box (-13) 17 4096) (.box (-13) 19 4096)) (.box (-7) 11 2048) (.split (.box (-11) 17 4096) (.box (-11) 19 4096) (.box (-9) 17 4096) (.box (-9) 19 4096)) (.split (.box (-11) 21 4096) (.box (-11) 23 4096) (.box (-9) 21 4096) (.box (-9) 23 4096))) (.split (.box (-7) 13 2048) (.box (-7) 15 2048) (.box (-5) 13 2048) (.box (-5) 15 2048)) (.split (.split (.box (-7) 17 4096) (.box (-7) 19 4096) (.box (-5) 17 4096) (.box (-5) 19 4096)) (.box (-3) 11 2048) (.box (-1) 9 2048) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover27d107 : Certified face27.2 face27.1 (-1) 1 256 :=
  merge (-1) 1 256 cover27p108 cover27p109 cover27d110 cover27p147

private theorem cover27p149 : Certified face27.2 face27.1 (-3) 5 512 :=
  ⟨(.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.split (.box (-11) 17 2048) (.box (-11) 19 2048) (.box (-9) 17 2048) (.box (-9) 19 2048)) (.box (-5) 11 1024)),by decide +kernel⟩

private theorem cover27p150 : Certified face27.2 face27.1 (-3) 7 512 :=
  ⟨(.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)),by decide +kernel⟩

private theorem cover27p151 : Certified face27.2 face27.1 (-1) 5 512 :=
  ⟨(.split (.split (.box (-7) 17 2048) (.box (-7) 19 2048) (.box (-5) 17 2048) (.box (-5) 19 2048)) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.split (.box (-3) 21 2048) (.box (-3) 23 2048) (.box (-1) 21 2048) (.box (-1) 23 2048))),by decide +kernel⟩

private theorem cover27p152 : Certified face27.2 face27.1 (-1) 7 512 :=
  ⟨(.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.split (.box (-3) 25 2048) (.box (-3) 27 2048) (.box (-1) 25 2048) (.box (-1) 27 2048)) (.split (.box (-3) 29 2048) (.box (-3) 31 2048) (.box (-1) 29 2048) (.box (-1) 31 2048))),by decide +kernel⟩

private theorem cover27d148 : Certified face27.2 face27.1 (-1) 3 256 :=
  merge (-1) 3 256 cover27p149 cover27p150 cover27p151 cover27p152

private theorem cover27d104 : Certified face27.2 face27.1 (-1) 1 128 :=
  merge (-1) 1 128 cover27p105 cover27p106 cover27d107 cover27d148

private theorem cover27p154 : Certified face27.2 face27.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover27p155 : Certified face27.2 face27.1 (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem cover27p156 : Certified face27.2 face27.1 (-1) 5 256 :=
  ⟨(.split (.split (.box (-7) 17 1024) (.box (-7) 19 1024) (.box (-5) 17 1024) (.box (-5) 19 1024)) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.split (.box (-3) 37 2048) (.box (-3) 39 2048) (.box (-1) 37 2048) (.box (-1) 39 2048))) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover27p157 : Certified face27.2 face27.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.split (.box (-3) 49 2048) (.box (-3) 51 2048) (.box (-1) 49 2048) (.box (-1) 51 2048)) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover27d153 : Certified face27.2 face27.1 (-1) 3 128 :=
  merge (-1) 3 128 cover27p154 cover27p155 cover27p156 cover27p157

private theorem cover27d101 : Certified face27.2 face27.1 (-1) 1 64 :=
  merge (-1) 1 64 cover27p102 cover27p103 cover27d104 cover27d153

private theorem cover27p158 : Certified face27.2 face27.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover27d98 : Certified face27.2 face27.1 (-1) 1 32 :=
  merge (-1) 1 32 cover27p99 cover27p100 cover27d101 cover27p158

private theorem cover27p159 : Certified face27.2 face27.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover27d95 : Certified face27.2 face27.1 (-1) 1 16 :=
  merge (-1) 1 16 cover27p96 cover27p97 cover27d98 cover27p159

private theorem cover27p160 : Certified face27.2 face27.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover27d92 : Certified face27.2 face27.1 (-1) 1 8 :=
  merge (-1) 1 8 cover27p93 cover27p94 cover27d95 cover27p160

private theorem cover27p161 : Certified face27.2 face27.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover27d89 : Certified face27.2 face27.1 (-1) 1 4 :=
  merge (-1) 1 4 cover27p90 cover27p91 cover27d92 cover27p161

private theorem cover27p162 : Certified face27.2 face27.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover27d86 : Certified face27.2 face27.1 (-1) 1 2 :=
  merge (-1) 1 2 cover27p87 cover27p88 cover27d89 cover27p162

private theorem cover27p164 : Certified face27.2 face27.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover27p166 : Certified face27.2 face27.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover27p168 : Certified face27.2 face27.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover27p170 : Certified face27.2 face27.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover27p171 : Certified face27.2 face27.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover27p172 : Certified face27.2 face27.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover27p173 : Certified face27.2 face27.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover27d169 : Certified face27.2 face27.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover27p170 cover27p171 cover27p172 cover27p173

private theorem cover27p174 : Certified face27.2 face27.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover27p175 : Certified face27.2 face27.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover27d167 : Certified face27.2 face27.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover27p168 cover27d169 cover27p174 cover27p175

private theorem cover27p176 : Certified face27.2 face27.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover27p177 : Certified face27.2 face27.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover27d165 : Certified face27.2 face27.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover27p166 cover27d167 cover27p176 cover27p177

private theorem cover27p178 : Certified face27.2 face27.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover27p179 : Certified face27.2 face27.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover27d163 : Certified face27.2 face27.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover27p164 cover27d165 cover27p178 cover27p179

private theorem cover27p188 : Certified face27.2 face27.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.box 1 5 2048) (.box 1 7 2048) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover27p189 : Certified face27.2 face27.1 1 3 512 :=
  ⟨(.split (.split (.box 1 9 2048) (.box 1 11 2048) (.box 3 9 2048) (.box 3 11 2048)) (.split (.box 1 13 2048) (.box 1 15 2048) (.box 3 13 2048) (.box 3 15 2048)) (.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)) (.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048))),by decide +kernel⟩

private theorem cover27p190 : Certified face27.2 face27.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover27p191 : Certified face27.2 face27.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover27d187 : Certified face27.2 face27.1 1 1 256 :=
  merge 1 1 256 cover27p188 cover27p189 cover27p190 cover27p191

private theorem cover27p193 : Certified face27.2 face27.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)) (.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover27p194 : Certified face27.2 face27.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover27p195 : Certified face27.2 face27.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover27p196 : Certified face27.2 face27.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover27d192 : Certified face27.2 face27.1 1 3 256 :=
  merge 1 3 256 cover27p193 cover27p194 cover27p195 cover27p196

private theorem cover27p197 : Certified face27.2 face27.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover27p198 : Certified face27.2 face27.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover27d186 : Certified face27.2 face27.1 1 1 128 :=
  merge 1 1 128 cover27d187 cover27d192 cover27p197 cover27p198

private theorem cover27p201 : Certified face27.2 face27.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover27p202 : Certified face27.2 face27.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover27p203 : Certified face27.2 face27.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover27p204 : Certified face27.2 face27.1 3 11 512 :=
  ⟨(.split (.box 5 21 1024) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover27d200 : Certified face27.2 face27.1 1 5 256 :=
  merge 1 5 256 cover27p201 cover27p202 cover27p203 cover27p204

private theorem cover27p206 : Certified face27.2 face27.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover27p207 : Certified face27.2 face27.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover27p208 : Certified face27.2 face27.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover27p209 : Certified face27.2 face27.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover27d205 : Certified face27.2 face27.1 1 7 256 :=
  merge 1 7 256 cover27p206 cover27p207 cover27p208 cover27p209

private theorem cover27p210 : Certified face27.2 face27.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover27p211 : Certified face27.2 face27.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover27d199 : Certified face27.2 face27.1 1 3 128 :=
  merge 1 3 128 cover27d200 cover27d205 cover27p210 cover27p211

private theorem cover27p212 : Certified face27.2 face27.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover27p213 : Certified face27.2 face27.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover27d185 : Certified face27.2 face27.1 1 1 64 :=
  merge 1 1 64 cover27d186 cover27d199 cover27p212 cover27p213

private theorem cover27p214 : Certified face27.2 face27.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover27p215 : Certified face27.2 face27.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover27p216 : Certified face27.2 face27.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover27d184 : Certified face27.2 face27.1 1 1 32 :=
  merge 1 1 32 cover27d185 cover27p214 cover27p215 cover27p216

private theorem cover27p217 : Certified face27.2 face27.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover27p218 : Certified face27.2 face27.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover27p219 : Certified face27.2 face27.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover27d183 : Certified face27.2 face27.1 1 1 16 :=
  merge 1 1 16 cover27d184 cover27p217 cover27p218 cover27p219

private theorem cover27p220 : Certified face27.2 face27.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover27p221 : Certified face27.2 face27.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover27p222 : Certified face27.2 face27.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover27d182 : Certified face27.2 face27.1 1 1 8 :=
  merge 1 1 8 cover27d183 cover27p220 cover27p221 cover27p222

private theorem cover27p223 : Certified face27.2 face27.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover27p224 : Certified face27.2 face27.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover27p225 : Certified face27.2 face27.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover27d181 : Certified face27.2 face27.1 1 1 4 :=
  merge 1 1 4 cover27d182 cover27p223 cover27p224 cover27p225

private theorem cover27p226 : Certified face27.2 face27.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover27p227 : Certified face27.2 face27.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover27p228 : Certified face27.2 face27.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover27d180 : Certified face27.2 face27.1 1 1 2 :=
  merge 1 1 2 cover27d181 cover27p226 cover27p227 cover27p228

private theorem cover27d0 : Certified face27.2 face27.1 0 0 1 :=
  merge 0 0 1 cover27d1 cover27d86 cover27d163 cover27d180

theorem cover27 : Certified face27.2 face27.1 0 0 1 := cover27d0

end Page.Affine.Box
