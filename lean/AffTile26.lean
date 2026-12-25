module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover26p2 : Certified face26.2 face26.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover26p3 : Certified face26.2 face26.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover26p4 : Certified face26.2 face26.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover26p6 : Certified face26.2 face26.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover26p7 : Certified face26.2 face26.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover26p8 : Certified face26.2 face26.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover26p10 : Certified face26.2 face26.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover26p12 : Certified face26.2 face26.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.box (-13) (-7) 64) (.split (.box (-27) (-11) 128) (.split (.box (-55) (-19) 256) (.box (-55) (-17) 256) (.box (-53) (-19) 256) (.box (-53) (-17) 256)) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover26p13 : Certified face26.2 face26.1 (-7) (-1) 32 :=
  ⟨(.split (.split (.box (-31) (-7) 128) (.box (-31) (-5) 128) (.box (-29) (-7) 128) (.box (-29) (-5) 128)) (.box (-15) (-1) 64) (.split (.split (.box (-55) (-15) 256) (.box (-55) (-13) 256) (.box (-53) (-15) 256) (.box (-53) (-13) 256)) (.box (-27) (-5) 128) (.split (.box (-51) (-15) 256) (.box (-51) (-13) 256) (.box (-49) (-15) 256) (.split (.box (-99) (-27) 512) (.box (-99) (-25) 512) (.box (-97) (-27) 512) (.box (-97) (-25) 512))) (.split (.box (-51) (-11) 256) (.box (-51) (-9) 256) (.split (.box (-99) (-23) 512) (.box (-99) (-21) 512) (.box (-97) (-23) 512) (.box (-97) (-21) 512)) (.box (-49) (-9) 256))) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover26p14 : Certified face26.2 face26.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover26p16 : Certified face26.2 face26.1 (-11) (-3) 64 :=
  ⟨(.split (.split (.box (-47) (-15) 256) (.split (.box (-95) (-27) 512) (.box (-95) (-25) 512) (.box (-93) (-27) 512) (.box (-93) (-25) 512)) (.box (-45) (-15) 256) (.split (.box (-91) (-27) 512) (.box (-91) (-25) 512) (.box (-89) (-27) 512) (.box (-89) (-25) 512))) (.split (.box (-47) (-11) 256) (.box (-47) (-9) 256) (.box (-45) (-11) 256) (.box (-45) (-9) 256)) (.split (.box (-43) (-15) 256) (.box (-43) (-13) 256) (.box (-41) (-15) 256) (.box (-41) (-13) 256)) (.split (.split (.box (-87) (-23) 512) (.box (-87) (-21) 512) (.box (-85) (-23) 512) (.box (-85) (-21) 512)) (.box (-43) (-9) 256) (.split (.box (-83) (-23) 512) (.box (-83) (-21) 512) (.box (-81) (-23) 512) (.box (-81) (-21) 512)) (.box (-41) (-9) 256))),by decide +kernel⟩

private theorem cover26p17 : Certified face26.2 face26.1 (-11) (-1) 64 :=
  ⟨(.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem cover26p18 : Certified face26.2 face26.1 (-9) (-3) 64 :=
  ⟨(.split (.split (.box (-39) (-15) 256) (.box (-39) (-13) 256) (.box (-37) (-15) 256) (.box (-37) (-13) 256)) (.split (.split (.box (-79) (-23) 512) (.box (-79) (-21) 512) (.box (-77) (-23) 512) (.box (-77) (-21) 512)) (.box (-39) (-9) 256) (.split (.box (-75) (-23) 512) (.box (-75) (-21) 512) (.box (-73) (-23) 512) (.box (-73) (-21) 512)) (.box (-37) (-9) 256)) (.split (.box (-35) (-15) 256) (.box (-35) (-13) 256) (.box (-33) (-15) 256) (.box (-33) (-13) 256)) (.split (.split (.box (-71) (-23) 512) (.box (-71) (-21) 512) (.box (-69) (-23) 512) (.box (-69) (-21) 512)) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.split (.box (-67) (-19) 512) (.box (-67) (-17) 512) (.box (-65) (-19) 512) (.box (-65) (-17) 512)))),by decide +kernel⟩

private theorem cover26p19 : Certified face26.2 face26.1 (-9) (-1) 64 :=
  ⟨(.split (.split (.box (-39) (-7) 256) (.box (-39) (-5) 256) (.box (-37) (-7) 256) (.box (-37) (-5) 256)) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128)),by decide +kernel⟩

private theorem cover26d15 : Certified face26.2 face26.1 (-5) (-1) 32 :=
  merge (-5) (-1) 32 cover26p16 cover26p17 cover26p18 cover26p19

private theorem cover26d11 : Certified face26.2 face26.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover26p12 cover26p13 cover26p14 cover26d15

private theorem cover26p20 : Certified face26.2 face26.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover26p22 : Certified face26.2 face26.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover26p24 : Certified face26.2 face26.1 (-7) (-3) 64 :=
  ⟨(.split (.split (.box (-31) (-15) 256) (.box (-31) (-13) 256) (.box (-29) (-15) 256) (.box (-29) (-13) 256)) (.split (.box (-31) (-11) 256) (.split (.box (-63) (-19) 512) (.box (-63) (-17) 512) (.box (-61) (-19) 512) (.box (-61) (-17) 512)) (.box (-29) (-11) 256) (.split (.box (-59) (-19) 512) (.box (-59) (-17) 512) (.box (-57) (-19) 512) (.box (-57) (-17) 512))) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.split (.box (-55) (-19) 512) (.box (-55) (-17) 512) (.box (-53) (-19) 512) (.box (-53) (-17) 512)) (.box (-25) (-11) 256) (.split (.box (-51) (-19) 512) (.box (-51) (-17) 512) (.box (-49) (-19) 512) (.box (-49) (-17) 512)))),by decide +kernel⟩

private theorem cover26p25 : Certified face26.2 face26.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.split (.box (-63) (-15) 512) (.box (-63) (-13) 512) (.box (-61) (-15) 512) (.box (-61) (-13) 512)) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.split (.box (-51) (-15) 512) (.box (-51) (-13) 512) (.box (-49) (-15) 512) (.box (-49) (-13) 512)) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover26p26 : Certified face26.2 face26.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover26p28 : Certified face26.2 face26.1 (-11) (-3) 128 :=
  ⟨(.split (.split (.box (-47) (-15) 512) (.box (-47) (-13) 512) (.box (-45) (-15) 512) (.box (-45) (-13) 512)) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.split (.box (-43) (-15) 512) (.box (-43) (-13) 512) (.box (-41) (-15) 512) (.box (-41) (-13) 512)) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover26p29 : Certified face26.2 face26.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover26p30 : Certified face26.2 face26.1 (-9) (-3) 128 :=
  ⟨(.split (.split (.box (-39) (-15) 512) (.box (-39) (-13) 512) (.box (-37) (-15) 512) (.box (-37) (-13) 512)) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.split (.box (-35) (-15) 512) (.box (-35) (-13) 512) (.box (-33) (-15) 512) (.box (-33) (-13) 512)) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem cover26p31 : Certified face26.2 face26.1 (-9) (-1) 128 :=
  ⟨(.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem cover26d27 : Certified face26.2 face26.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover26p28 cover26p29 cover26p30 cover26p31

private theorem cover26d23 : Certified face26.2 face26.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover26p24 cover26p25 cover26p26 cover26d27

private theorem cover26p32 : Certified face26.2 face26.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover26p34 : Certified face26.2 face26.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover26p36 : Certified face26.2 face26.1 (-7) (-3) 128 :=
  ⟨(.split (.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.split (.box (-59) (-19) 1024) (.box (-59) (-17) 1024) (.box (-57) (-19) 1024) (.box (-57) (-17) 1024))) (.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)) (.split (.box (-27) (-11) 512) (.split (.box (-55) (-19) 1024) (.box (-55) (-17) 1024) (.box (-53) (-19) 1024) (.box (-53) (-17) 1024)) (.box (-25) (-11) 512) (.split (.box (-51) (-19) 1024) (.box (-51) (-17) 1024) (.box (-49) (-19) 1024) (.box (-49) (-17) 1024)))),by decide +kernel⟩

private theorem cover26p37 : Certified face26.2 face26.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.box (-15) (-1) 256) (.split (.split (.box (-55) (-15) 1024) (.box (-55) (-13) 1024) (.box (-53) (-15) 1024) (.box (-53) (-13) 1024)) (.box (-27) (-5) 512) (.split (.box (-51) (-15) 1024) (.box (-51) (-13) 1024) (.box (-49) (-15) 1024) (.box (-49) (-13) 1024)) (.box (-25) (-5) 512)) (.box (-13) (-1) 256)),by decide +kernel⟩

private theorem cover26p38 : Certified face26.2 face26.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.split (.box (-47) (-19) 1024) (.box (-47) (-17) 1024) (.box (-45) (-19) 1024) (.box (-45) (-17) 1024)) (.box (-21) (-11) 512) (.split (.box (-43) (-19) 1024) (.box (-43) (-17) 1024) (.box (-41) (-19) 1024) (.box (-41) (-17) 1024))) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.split (.box (-39) (-19) 1024) (.box (-39) (-17) 1024) (.box (-37) (-19) 1024) (.box (-37) (-17) 1024)) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover26p40 : Certified face26.2 face26.1 (-11) (-3) 256 :=
  ⟨(.split (.split (.box (-47) (-15) 1024) (.box (-47) (-13) 1024) (.box (-45) (-15) 1024) (.box (-45) (-13) 1024)) (.box (-23) (-5) 512) (.split (.box (-43) (-15) 1024) (.box (-43) (-13) 1024) (.box (-41) (-15) 1024) (.box (-41) (-13) 1024)) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.box (-41) (-11) 1024) (.box (-41) (-9) 1024))),by decide +kernel⟩

private theorem cover26p41 : Certified face26.2 face26.1 (-11) (-1) 256 :=
  ⟨(.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)),by decide +kernel⟩

private theorem cover26p42 : Certified face26.2 face26.1 (-9) (-3) 256 :=
  ⟨(.split (.split (.box (-39) (-15) 1024) (.box (-39) (-13) 1024) (.box (-37) (-15) 1024) (.box (-37) (-13) 1024)) (.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.box (-37) (-11) 1024) (.box (-37) (-9) 1024)) (.split (.box (-35) (-15) 1024) (.split (.box (-71) (-27) 2048) (.box (-71) (-25) 2048) (.box (-69) (-27) 2048) (.box (-69) (-25) 2048)) (.box (-33) (-15) 1024) (.split (.box (-67) (-27) 2048) (.box (-67) (-25) 2048) (.box (-65) (-27) 2048) (.box (-65) (-25) 2048))) (.split (.split (.box (-71) (-23) 2048) (.box (-71) (-21) 2048) (.box (-69) (-23) 2048) (.box (-69) (-21) 2048)) (.box (-35) (-9) 1024) (.split (.box (-67) (-23) 2048) (.box (-67) (-21) 2048) (.box (-65) (-23) 2048) (.box (-65) (-21) 2048)) (.box (-33) (-9) 1024))),by decide +kernel⟩

private theorem cover26p43 : Certified face26.2 face26.1 (-9) (-1) 256 :=
  ⟨(.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover26d39 : Certified face26.2 face26.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover26p40 cover26p41 cover26p42 cover26p43

private theorem cover26d35 : Certified face26.2 face26.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover26p36 cover26p37 cover26p38 cover26d39

private theorem cover26p44 : Certified face26.2 face26.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover26p46 : Certified face26.2 face26.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover26p49 : Certified face26.2 face26.1 (-15) (-7) 512 :=
  ⟨(.split (.box (-31) (-15) 1024) (.split (.box (-63) (-27) 2048) (.box (-63) (-25) 2048) (.box (-61) (-27) 2048) (.box (-61) (-25) 2048)) (.box (-29) (-15) 1024) (.split (.box (-59) (-27) 2048) (.box (-59) (-25) 2048) (.box (-57) (-27) 2048) (.box (-57) (-25) 2048))),by decide +kernel⟩

private theorem cover26p50 : Certified face26.2 face26.1 (-15) (-5) 512 :=
  ⟨(.split (.split (.box (-63) (-23) 2048) (.box (-63) (-21) 2048) (.box (-61) (-23) 2048) (.box (-61) (-21) 2048)) (.box (-31) (-9) 1024) (.split (.box (-59) (-23) 2048) (.box (-59) (-21) 2048) (.box (-57) (-23) 2048) (.box (-57) (-21) 2048)) (.split (.box (-59) (-19) 2048) (.box (-59) (-17) 2048) (.box (-57) (-19) 2048) (.box (-57) (-17) 2048))),by decide +kernel⟩

private theorem cover26p51 : Certified face26.2 face26.1 (-13) (-7) 512 :=
  ⟨(.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)),by decide +kernel⟩

private theorem cover26p52 : Certified face26.2 face26.1 (-13) (-5) 512 :=
  ⟨(.split (.split (.box (-55) (-23) 2048) (.box (-55) (-21) 2048) (.box (-53) (-23) 2048) (.box (-53) (-21) 2048)) (.split (.box (-55) (-19) 2048) (.box (-55) (-17) 2048) (.box (-53) (-19) 2048) (.box (-53) (-17) 2048)) (.split (.box (-51) (-23) 2048) (.box (-51) (-21) 2048) (.box (-49) (-23) 2048) (.box (-49) (-21) 2048)) (.split (.box (-51) (-19) 2048) (.box (-51) (-17) 2048) (.box (-49) (-19) 2048) (.box (-49) (-17) 2048))),by decide +kernel⟩

private theorem cover26d48 : Certified face26.2 face26.1 (-7) (-3) 256 :=
  merge (-7) (-3) 256 cover26p49 cover26p50 cover26p51 cover26p52

private theorem cover26p53 : Certified face26.2 face26.1 (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.box (-25) (-7) 1024) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover26p55 : Certified face26.2 face26.1 (-11) (-7) 512 :=
  ⟨(.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)),by decide +kernel⟩

private theorem cover26p56 : Certified face26.2 face26.1 (-11) (-5) 512 :=
  ⟨(.split (.split (.box (-47) (-23) 2048) (.box (-47) (-21) 2048) (.box (-45) (-23) 2048) (.box (-45) (-21) 2048)) (.split (.box (-47) (-19) 2048) (.box (-47) (-17) 2048) (.box (-45) (-19) 2048) (.box (-45) (-17) 2048)) (.split (.box (-43) (-23) 2048) (.box (-43) (-21) 2048) (.box (-41) (-23) 2048) (.box (-41) (-21) 2048)) (.split (.box (-43) (-19) 2048) (.box (-43) (-17) 2048) (.box (-41) (-19) 2048) (.box (-41) (-17) 2048))),by decide +kernel⟩

private theorem cover26p57 : Certified face26.2 face26.1 (-9) (-7) 512 :=
  ⟨(.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)),by decide +kernel⟩

private theorem cover26p58 : Certified face26.2 face26.1 (-9) (-5) 512 :=
  ⟨(.split (.box (-19) (-11) 1024) (.split (.box (-39) (-19) 2048) (.box (-39) (-17) 2048) (.box (-37) (-19) 2048) (.box (-37) (-17) 2048)) (.box (-17) (-11) 1024) (.split (.box (-35) (-19) 2048) (.box (-35) (-17) 2048) (.box (-33) (-19) 2048) (.box (-33) (-17) 2048))),by decide +kernel⟩

private theorem cover26d54 : Certified face26.2 face26.1 (-5) (-3) 256 :=
  merge (-5) (-3) 256 cover26p55 cover26p56 cover26p57 cover26p58

private theorem cover26p59 : Certified face26.2 face26.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.split (.box (-43) (-15) 2048) (.box (-43) (-13) 2048) (.box (-41) (-15) 2048) (.box (-41) (-13) 2048)) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.split (.box (-39) (-15) 2048) (.box (-39) (-13) 2048) (.box (-37) (-15) 2048) (.box (-37) (-13) 2048)) (.box (-19) (-5) 1024) (.box (-17) (-7) 1024) (.box (-17) (-5) 1024)) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem cover26d47 : Certified face26.2 face26.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover26d48 cover26p53 cover26d54 cover26p59

private theorem cover26p60 : Certified face26.2 face26.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover26p62 : Certified face26.2 face26.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.box (-15) (-9) 1024) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover26p63 : Certified face26.2 face26.1 (-3) (-1) 256 :=
  ⟨(.split (.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)) (.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)) (.split (.box (-11) (-7) 1024) (.split (.box (-23) (-11) 2048) (.box (-23) (-9) 2048) (.box (-21) (-11) 2048) (.box (-21) (-9) 2048)) (.box (-9) (-7) 1024) (.split (.box (-19) (-11) 2048) (.box (-19) (-9) 2048) (.box (-17) (-11) 2048) (.box (-17) (-9) 2048))) (.split (.split (.box (-23) (-7) 2048) (.box (-23) (-5) 2048) (.box (-21) (-7) 2048) (.box (-21) (-5) 2048)) (.box (-11) (-1) 1024) (.split (.box (-19) (-7) 2048) (.box (-19) (-5) 2048) (.box (-17) (-7) 2048) (.box (-17) (-5) 2048)) (.split (.box (-19) (-3) 2048) (.box (-19) (-1) 2048) (.box (-17) (-3) 2048) (.box (-17) (-1) 2048)))),by decide +kernel⟩

private theorem cover26p64 : Certified face26.2 face26.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover26p66 : Certified face26.2 face26.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover26p67 : Certified face26.2 face26.1 (-3) (-1) 512 :=
  ⟨(.split (.split (.box (-15) (-7) 2048) (.box (-15) (-5) 2048) (.box (-13) (-7) 2048) (.box (-13) (-5) 2048)) (.split (.box (-15) (-3) 2048) (.box (-15) (-1) 2048) (.box (-13) (-3) 2048) (.box (-13) (-1) 2048)) (.split (.box (-11) (-7) 2048) (.split (.box (-23) (-11) 4096) (.box (-23) (-9) 4096) (.box (-21) (-11) 4096) (.box (-21) (-9) 4096)) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.box (-19) (-9) 4096) (.box (-17) (-11) 4096) (.box (-17) (-9) 4096))) (.split (.split (.box (-23) (-7) 4096) (.box (-23) (-5) 4096) (.box (-21) (-7) 4096) (.box (-21) (-5) 4096)) (.box (-11) (-1) 2048) (.split (.box (-19) (-7) 4096) (.box (-19) (-5) 4096) (.box (-17) (-7) 4096) (.box (-17) (-5) 4096)) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover26p68 : Certified face26.2 face26.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover26p70 : Certified face26.2 face26.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.split (.box (-31) (-19) 8192) (.box (-31) (-17) 8192) (.box (-29) (-19) 8192) (.box (-29) (-17) 8192)) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.box (-5) (-5) 2048)),by decide +kernel⟩

private theorem cover26p72 : Certified face26.2 face26.1 (-7) (-3) 2048 :=
  ⟨(.split (.split (.box (-31) (-15) 8192) (.box (-31) (-13) 8192) (.box (-29) (-15) 8192) (.box (-29) (-13) 8192)) (.box (-15) (-5) 4096) (.split (.box (-27) (-15) 8192) (.box (-27) (-13) 8192) (.box (-25) (-15) 8192) (.box (-25) (-13) 8192)) (.split (.box (-27) (-11) 8192) (.box (-27) (-9) 8192) (.box (-25) (-11) 8192) (.box (-25) (-9) 8192))),by decide +kernel⟩

private theorem cover26p73 : Certified face26.2 face26.1 (-7) (-1) 2048 :=
  ⟨(.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.split (.box (-27) (-7) 8192) (.box (-27) (-5) 8192) (.box (-25) (-7) 8192) (.box (-25) (-5) 8192)) (.box (-13) (-1) 4096)),by decide +kernel⟩

private theorem cover26p74 : Certified face26.2 face26.1 (-5) (-3) 2048 :=
  ⟨(.split (.box (-11) (-7) 4096) (.split (.box (-23) (-11) 8192) (.box (-23) (-9) 8192) (.box (-21) (-11) 8192) (.box (-21) (-9) 8192)) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)),by decide +kernel⟩

private theorem cover26p75 : Certified face26.2 face26.1 (-5) (-1) 2048 :=
  ⟨(.split (.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.box (-21) (-7) 8192) (.box (-21) (-5) 8192)) (.split (.box (-23) (-3) 8192) (.box (-23) (-1) 8192) (.box (-21) (-3) 8192) (.box (-21) (-1) 8192)) (.box (-9) (-3) 4096) (.box (-9) (-1) 4096)),by decide +kernel⟩

private theorem cover26d71 : Certified face26.2 face26.1 (-3) (-1) 1024 :=
  merge (-3) (-1) 1024 cover26p72 cover26p73 cover26p74 cover26p75

private theorem cover26p76 : Certified face26.2 face26.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover26p77 : Certified face26.2 face26.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover26d69 : Certified face26.2 face26.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover26p70 cover26d71 cover26p76 cover26p77

private theorem cover26d65 : Certified face26.2 face26.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover26p66 cover26p67 cover26p68 cover26d69

private theorem cover26d61 : Certified face26.2 face26.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover26p62 cover26p63 cover26p64 cover26d65

private theorem cover26d45 : Certified face26.2 face26.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover26p46 cover26d47 cover26p60 cover26d61

private theorem cover26d33 : Certified face26.2 face26.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover26p34 cover26d35 cover26p44 cover26d45

private theorem cover26d21 : Certified face26.2 face26.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover26p22 cover26d23 cover26p32 cover26d33

private theorem cover26d9 : Certified face26.2 face26.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover26p10 cover26d11 cover26p20 cover26d21

private theorem cover26d5 : Certified face26.2 face26.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover26p6 cover26p7 cover26p8 cover26d9

private theorem cover26d1 : Certified face26.2 face26.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover26p2 cover26p3 cover26p4 cover26d5

private theorem cover26p79 : Certified face26.2 face26.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover26p80 : Certified face26.2 face26.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover26p82 : Certified face26.2 face26.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.box (-9) 1 32) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover26p83 : Certified face26.2 face26.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover26p85 : Certified face26.2 face26.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.split (.box (-27) 1 128) (.box (-27) 3 128) (.box (-25) 1 128) (.box (-25) 3 128)) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.split (.box (-39) 5 256) (.box (-39) 7 256) (.box (-37) 5 256) (.box (-37) 7 256)) (.box (-17) 1 128) (.split (.box (-35) 5 256) (.box (-35) 7 256) (.box (-33) 5 256) (.box (-33) 7 256))) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover26p86 : Certified face26.2 face26.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover26p89 : Certified face26.2 face26.1 (-7) 1 64 :=
  ⟨(.split (.box (-15) 1 128) (.split (.box (-31) 5 256) (.box (-31) 7 256) (.box (-29) 5 256) (.box (-29) 7 256)) (.box (-13) 1 128) (.split (.box (-27) 5 256) (.box (-27) 7 256) (.box (-25) 5 256) (.box (-25) 7 256))),by decide +kernel⟩

private theorem cover26p90 : Certified face26.2 face26.1 (-7) 3 64 :=
  ⟨(.box (-7) 3 64),by decide +kernel⟩

private theorem cover26p91 : Certified face26.2 face26.1 (-5) 1 64 :=
  ⟨(.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.split (.box (-43) 9 512) (.box (-43) 11 512) (.box (-41) 9 512) (.box (-41) 11 512)) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.split (.box (-39) 9 512) (.box (-39) 11 512) (.box (-37) 9 512) (.box (-37) 11 512)) (.split (.box (-39) 13 512) (.box (-39) 15 512) (.box (-37) 13 512) (.box (-37) 15 512)) (.box (-17) 5 256) (.split (.box (-35) 13 512) (.box (-35) 15 512) (.box (-33) 13 512) (.box (-33) 15 512)))),by decide +kernel⟩

private theorem cover26p92 : Certified face26.2 face26.1 (-5) 3 64 :=
  ⟨(.box (-5) 3 64),by decide +kernel⟩

private theorem cover26d88 : Certified face26.2 face26.1 (-3) 1 32 :=
  merge (-3) 1 32 cover26p89 cover26p90 cover26p91 cover26p92

private theorem cover26p93 : Certified face26.2 face26.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover26p95 : Certified face26.2 face26.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)) (.split (.box (-11) 1 256) (.box (-11) 3 256) (.box (-9) 1 256) (.box (-9) 3 256)) (.split (.box (-11) 5 256) (.box (-11) 7 256) (.box (-9) 5 256) (.box (-9) 7 256))),by decide +kernel⟩

private theorem cover26p96 : Certified face26.2 face26.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover26p98 : Certified face26.2 face26.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.box (-7) 3 256) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512))),by decide +kernel⟩

private theorem cover26p99 : Certified face26.2 face26.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.box (-7) 7 256) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover26p101 : Certified face26.2 face26.1 (-3) 1 256 :=
  ⟨(.split (.split (.box (-15) 1 1024) (.box (-15) 3 1024) (.box (-13) 1 1024) (.box (-13) 3 1024)) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover26p102 : Certified face26.2 face26.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.split (.box (-11) 9 1024) (.box (-11) 11 1024) (.box (-9) 9 1024) (.box (-9) 11 1024)) (.split (.box (-11) 13 1024) (.box (-11) 15 1024) (.box (-9) 13 1024) (.box (-9) 15 1024))),by decide +kernel⟩

private theorem cover26p104 : Certified face26.2 face26.1 (-3) 1 512 :=
  ⟨(.split (.split (.box (-15) 1 2048) (.box (-15) 3 2048) (.box (-13) 1 2048) (.box (-13) 3 2048)) (.split (.box (-15) 5 2048) (.box (-15) 7 2048) (.box (-13) 5 2048) (.box (-13) 7 2048)) (.split (.box (-11) 1 2048) (.box (-11) 3 2048) (.box (-9) 1 2048) (.box (-9) 3 2048)) (.split (.box (-11) 5 2048) (.box (-11) 7 2048) (.box (-9) 5 2048) (.box (-9) 7 2048))),by decide +kernel⟩

private theorem cover26p105 : Certified face26.2 face26.1 (-3) 3 512 :=
  ⟨(.split (.split (.box (-15) 9 2048) (.box (-15) 11 2048) (.box (-13) 9 2048) (.box (-13) 11 2048)) (.split (.box (-15) 13 2048) (.box (-15) 15 2048) (.box (-13) 13 2048) (.box (-13) 15 2048)) (.split (.box (-11) 9 2048) (.box (-11) 11 2048) (.box (-9) 9 2048) (.box (-9) 11 2048)) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover26p107 : Certified face26.2 face26.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.split (.box (-11) 5 4096) (.box (-11) 7 4096) (.box (-9) 5 4096) (.box (-9) 7 4096))),by decide +kernel⟩

private theorem cover26p108 : Certified face26.2 face26.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.split (.box (-11) 9 4096) (.box (-11) 11 4096) (.box (-9) 9 4096) (.box (-9) 11 4096)) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover26p109 : Certified face26.2 face26.1 (-1) 1 1024 :=
  ⟨(.split (.split (.box (-7) 1 4096) (.box (-7) 3 4096) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.box (-5) 5 4096) (.box (-5) 7 4096)) (.box (-1) 1 2048) (.split (.box (-3) 5 4096) (.box (-3) 7 4096) (.box (-1) 5 4096) (.box (-1) 7 4096))),by decide +kernel⟩

private theorem cover26p110 : Certified face26.2 face26.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.split (.box (-7) 13 4096) (.box (-7) 15 4096) (.box (-5) 13 4096) (.box (-5) 15 4096)) (.split (.box (-3) 9 4096) (.box (-3) 11 4096) (.box (-1) 9 4096) (.box (-1) 11 4096)) (.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.box (-1) 13 4096) (.box (-1) 15 4096))),by decide +kernel⟩

private theorem cover26d106 : Certified face26.2 face26.1 (-1) 1 512 :=
  merge (-1) 1 512 cover26p107 cover26p108 cover26p109 cover26p110

private theorem cover26p111 : Certified face26.2 face26.1 (-1) 3 512 :=
  ⟨(.split (.split (.box (-7) 9 2048) (.box (-7) 11 2048) (.box (-5) 9 2048) (.box (-5) 11 2048)) (.split (.box (-7) 13 2048) (.box (-7) 15 2048) (.box (-5) 13 2048) (.box (-5) 15 2048)) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover26d103 : Certified face26.2 face26.1 (-1) 1 256 :=
  merge (-1) 1 256 cover26p104 cover26p105 cover26d106 cover26p111

private theorem cover26p112 : Certified face26.2 face26.1 (-1) 3 256 :=
  ⟨(.split (.split (.split (.box (-15) 17 2048) (.box (-15) 19 2048) (.box (-13) 17 2048) (.box (-13) 19 2048)) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)) (.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)) (.split (.split (.box (-7) 17 2048) (.box (-7) 19 2048) (.box (-5) 17 2048) (.box (-5) 19 2048)) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.split (.box (-3) 21 2048) (.box (-3) 23 2048) (.box (-1) 21 2048) (.box (-1) 23 2048))) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.split (.box (-3) 25 2048) (.box (-3) 27 2048) (.box (-1) 25 2048) (.box (-1) 27 2048)) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover26d100 : Certified face26.2 face26.1 (-1) 1 128 :=
  merge (-1) 1 128 cover26p101 cover26p102 cover26d103 cover26p112

private theorem cover26p114 : Certified face26.2 face26.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.split (.box (-11) 17 1024) (.box (-11) 19 1024) (.box (-9) 17 1024) (.box (-9) 19 1024)) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover26p115 : Certified face26.2 face26.1 (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem cover26p116 : Certified face26.2 face26.1 (-1) 5 256 :=
  ⟨(.split (.split (.box (-7) 17 1024) (.box (-7) 19 1024) (.box (-5) 17 1024) (.box (-5) 19 1024)) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.split (.box (-3) 33 2048) (.box (-3) 35 2048) (.box (-1) 33 2048) (.box (-1) 35 2048)) (.split (.box (-3) 37 2048) (.box (-3) 39 2048) (.box (-1) 37 2048) (.box (-1) 39 2048))) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover26p117 : Certified face26.2 face26.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.split (.box (-3) 49 2048) (.box (-3) 51 2048) (.box (-1) 49 2048) (.box (-1) 51 2048)) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover26d113 : Certified face26.2 face26.1 (-1) 3 128 :=
  merge (-1) 3 128 cover26p114 cover26p115 cover26p116 cover26p117

private theorem cover26d97 : Certified face26.2 face26.1 (-1) 1 64 :=
  merge (-1) 1 64 cover26p98 cover26p99 cover26d100 cover26d113

private theorem cover26p118 : Certified face26.2 face26.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover26d94 : Certified face26.2 face26.1 (-1) 1 32 :=
  merge (-1) 1 32 cover26p95 cover26p96 cover26d97 cover26p118

private theorem cover26p119 : Certified face26.2 face26.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover26d87 : Certified face26.2 face26.1 (-1) 1 16 :=
  merge (-1) 1 16 cover26d88 cover26p93 cover26d94 cover26p119

private theorem cover26p120 : Certified face26.2 face26.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover26d84 : Certified face26.2 face26.1 (-1) 1 8 :=
  merge (-1) 1 8 cover26p85 cover26p86 cover26d87 cover26p120

private theorem cover26p121 : Certified face26.2 face26.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover26d81 : Certified face26.2 face26.1 (-1) 1 4 :=
  merge (-1) 1 4 cover26p82 cover26p83 cover26d84 cover26p121

private theorem cover26p122 : Certified face26.2 face26.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover26d78 : Certified face26.2 face26.1 (-1) 1 2 :=
  merge (-1) 1 2 cover26p79 cover26p80 cover26d81 cover26p122

private theorem cover26p124 : Certified face26.2 face26.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover26p126 : Certified face26.2 face26.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover26p128 : Certified face26.2 face26.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover26p130 : Certified face26.2 face26.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover26p131 : Certified face26.2 face26.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover26p132 : Certified face26.2 face26.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover26p133 : Certified face26.2 face26.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover26d129 : Certified face26.2 face26.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover26p130 cover26p131 cover26p132 cover26p133

private theorem cover26p134 : Certified face26.2 face26.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover26p135 : Certified face26.2 face26.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover26d127 : Certified face26.2 face26.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover26p128 cover26d129 cover26p134 cover26p135

private theorem cover26p136 : Certified face26.2 face26.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover26p137 : Certified face26.2 face26.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover26d125 : Certified face26.2 face26.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover26p126 cover26d127 cover26p136 cover26p137

private theorem cover26p138 : Certified face26.2 face26.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover26p139 : Certified face26.2 face26.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover26d123 : Certified face26.2 face26.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover26p124 cover26d125 cover26p138 cover26p139

private theorem cover26p148 : Certified face26.2 face26.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.box 1 5 2048) (.split (.box 1 13 4096) (.box 1 15 4096) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover26p149 : Certified face26.2 face26.1 1 3 512 :=
  ⟨(.split (.split (.split (.box 1 17 4096) (.box 1 19 4096) (.box 3 17 4096) (.box 3 19 4096)) (.split (.box 1 21 4096) (.box 1 23 4096) (.box 3 21 4096) (.box 3 23 4096)) (.box 3 9 2048) (.box 3 11 2048)) (.split (.box 1 13 2048) (.box 1 15 2048) (.box 3 13 2048) (.box 3 15 2048)) (.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)) (.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048))),by decide +kernel⟩

private theorem cover26p150 : Certified face26.2 face26.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover26p151 : Certified face26.2 face26.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover26d147 : Certified face26.2 face26.1 1 1 256 :=
  merge 1 1 256 cover26p148 cover26p149 cover26p150 cover26p151

private theorem cover26p153 : Certified face26.2 face26.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)) (.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover26p154 : Certified face26.2 face26.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover26p155 : Certified face26.2 face26.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover26p156 : Certified face26.2 face26.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover26d152 : Certified face26.2 face26.1 1 3 256 :=
  merge 1 3 256 cover26p153 cover26p154 cover26p155 cover26p156

private theorem cover26p157 : Certified face26.2 face26.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover26p158 : Certified face26.2 face26.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover26d146 : Certified face26.2 face26.1 1 1 128 :=
  merge 1 1 128 cover26d147 cover26d152 cover26p157 cover26p158

private theorem cover26p161 : Certified face26.2 face26.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover26p162 : Certified face26.2 face26.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.split (.box 1 89 4096) (.box 1 91 4096) (.box 3 89 4096) (.box 3 91 4096)) (.split (.box 1 93 4096) (.box 1 95 4096) (.box 3 93 4096) (.box 3 95 4096)) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover26p163 : Certified face26.2 face26.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover26p164 : Certified face26.2 face26.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover26d160 : Certified face26.2 face26.1 1 5 256 :=
  merge 1 5 256 cover26p161 cover26p162 cover26p163 cover26p164

private theorem cover26p166 : Certified face26.2 face26.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover26p167 : Certified face26.2 face26.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover26p168 : Certified face26.2 face26.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover26p169 : Certified face26.2 face26.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover26d165 : Certified face26.2 face26.1 1 7 256 :=
  merge 1 7 256 cover26p166 cover26p167 cover26p168 cover26p169

private theorem cover26p170 : Certified face26.2 face26.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover26p171 : Certified face26.2 face26.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover26d159 : Certified face26.2 face26.1 1 3 128 :=
  merge 1 3 128 cover26d160 cover26d165 cover26p170 cover26p171

private theorem cover26p172 : Certified face26.2 face26.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover26p173 : Certified face26.2 face26.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover26d145 : Certified face26.2 face26.1 1 1 64 :=
  merge 1 1 64 cover26d146 cover26d159 cover26p172 cover26p173

private theorem cover26p174 : Certified face26.2 face26.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover26p175 : Certified face26.2 face26.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover26p176 : Certified face26.2 face26.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover26d144 : Certified face26.2 face26.1 1 1 32 :=
  merge 1 1 32 cover26d145 cover26p174 cover26p175 cover26p176

private theorem cover26p177 : Certified face26.2 face26.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover26p178 : Certified face26.2 face26.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover26p179 : Certified face26.2 face26.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover26d143 : Certified face26.2 face26.1 1 1 16 :=
  merge 1 1 16 cover26d144 cover26p177 cover26p178 cover26p179

private theorem cover26p180 : Certified face26.2 face26.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover26p181 : Certified face26.2 face26.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover26p182 : Certified face26.2 face26.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover26d142 : Certified face26.2 face26.1 1 1 8 :=
  merge 1 1 8 cover26d143 cover26p180 cover26p181 cover26p182

private theorem cover26p183 : Certified face26.2 face26.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover26p184 : Certified face26.2 face26.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover26p185 : Certified face26.2 face26.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover26d141 : Certified face26.2 face26.1 1 1 4 :=
  merge 1 1 4 cover26d142 cover26p183 cover26p184 cover26p185

private theorem cover26p186 : Certified face26.2 face26.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover26p187 : Certified face26.2 face26.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover26p188 : Certified face26.2 face26.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover26d140 : Certified face26.2 face26.1 1 1 2 :=
  merge 1 1 2 cover26d141 cover26p186 cover26p187 cover26p188

private theorem cover26d0 : Certified face26.2 face26.1 0 0 1 :=
  merge 0 0 1 cover26d1 cover26d78 cover26d123 cover26d140

theorem cover26 : Certified face26.2 face26.1 0 0 1 := cover26d0

end Page.Affine.Box
