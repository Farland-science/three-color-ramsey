module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover25p2 : Certified face25.2 face25.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover25p3 : Certified face25.2 face25.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover25p4 : Certified face25.2 face25.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover25p6 : Certified face25.2 face25.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover25p7 : Certified face25.2 face25.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover25p8 : Certified face25.2 face25.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover25p10 : Certified face25.2 face25.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover25p12 : Certified face25.2 face25.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.box (-13) (-7) 64) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover25p13 : Certified face25.2 face25.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.split (.box (-51) (-15) 256) (.box (-51) (-13) 256) (.box (-49) (-15) 256) (.box (-49) (-13) 256)) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover25p14 : Certified face25.2 face25.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover25p16 : Certified face25.2 face25.1 (-11) (-3) 64 :=
  ⟨(.split (.split (.box (-47) (-15) 256) (.box (-47) (-13) 256) (.box (-45) (-15) 256) (.box (-45) (-13) 256)) (.split (.box (-47) (-11) 256) (.box (-47) (-9) 256) (.box (-45) (-11) 256) (.box (-45) (-9) 256)) (.split (.box (-43) (-15) 256) (.box (-43) (-13) 256) (.box (-41) (-15) 256) (.box (-41) (-13) 256)) (.split (.box (-43) (-11) 256) (.box (-43) (-9) 256) (.box (-41) (-11) 256) (.box (-41) (-9) 256))),by decide +kernel⟩

private theorem cover25p17 : Certified face25.2 face25.1 (-11) (-1) 64 :=
  ⟨(.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.split (.box (-43) (-7) 256) (.box (-43) (-5) 256) (.box (-41) (-7) 256) (.box (-41) (-5) 256)) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem cover25p18 : Certified face25.2 face25.1 (-9) (-3) 64 :=
  ⟨(.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))),by decide +kernel⟩

private theorem cover25p19 : Certified face25.2 face25.1 (-9) (-1) 64 :=
  ⟨(.split (.split (.box (-39) (-7) 256) (.box (-39) (-5) 256) (.box (-37) (-7) 256) (.box (-37) (-5) 256)) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128)),by decide +kernel⟩

private theorem cover25d15 : Certified face25.2 face25.1 (-5) (-1) 32 :=
  merge (-5) (-1) 32 cover25p16 cover25p17 cover25p18 cover25p19

private theorem cover25d11 : Certified face25.2 face25.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover25p12 cover25p13 cover25p14 cover25d15

private theorem cover25p20 : Certified face25.2 face25.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover25p22 : Certified face25.2 face25.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover25p24 : Certified face25.2 face25.1 (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.box (-13) (-7) 128) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover25p25 : Certified face25.2 face25.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.split (.box (-55) (-15) 512) (.box (-55) (-13) 512) (.box (-53) (-15) 512) (.box (-53) (-13) 512)) (.box (-27) (-5) 256) (.split (.box (-51) (-15) 512) (.box (-51) (-13) 512) (.box (-49) (-15) 512) (.box (-49) (-13) 512)) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover25p26 : Certified face25.2 face25.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover25p28 : Certified face25.2 face25.1 (-11) (-3) 128 :=
  ⟨(.split (.split (.box (-47) (-15) 512) (.box (-47) (-13) 512) (.box (-45) (-15) 512) (.box (-45) (-13) 512)) (.box (-23) (-5) 256) (.split (.box (-43) (-15) 512) (.box (-43) (-13) 512) (.box (-41) (-15) 512) (.box (-41) (-13) 512)) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover25p29 : Certified face25.2 face25.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover25p30 : Certified face25.2 face25.1 (-9) (-3) 128 :=
  ⟨(.split (.split (.box (-39) (-15) 512) (.box (-39) (-13) 512) (.box (-37) (-15) 512) (.box (-37) (-13) 512)) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.split (.box (-35) (-15) 512) (.box (-35) (-13) 512) (.box (-33) (-15) 512) (.box (-33) (-13) 512)) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem cover25p31 : Certified face25.2 face25.1 (-9) (-1) 128 :=
  ⟨(.split (.split (.box (-39) (-7) 512) (.box (-39) (-5) 512) (.box (-37) (-7) 512) (.box (-37) (-5) 512)) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem cover25d27 : Certified face25.2 face25.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover25p28 cover25p29 cover25p30 cover25p31

private theorem cover25d23 : Certified face25.2 face25.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover25p24 cover25p25 cover25p26 cover25d27

private theorem cover25p32 : Certified face25.2 face25.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover25p34 : Certified face25.2 face25.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover25p36 : Certified face25.2 face25.1 (-7) (-3) 128 :=
  ⟨(.split (.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)) (.split (.box (-31) (-11) 512) (.split (.box (-63) (-19) 1024) (.box (-63) (-17) 1024) (.box (-61) (-19) 1024) (.box (-61) (-17) 1024)) (.box (-29) (-11) 512) (.split (.box (-59) (-19) 1024) (.box (-59) (-17) 1024) (.box (-57) (-19) 1024) (.box (-57) (-17) 1024))) (.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)) (.split (.box (-27) (-11) 512) (.split (.box (-55) (-19) 1024) (.box (-55) (-17) 1024) (.box (-53) (-19) 1024) (.box (-53) (-17) 1024)) (.box (-25) (-11) 512) (.split (.box (-51) (-19) 1024) (.box (-51) (-17) 1024) (.box (-49) (-19) 1024) (.box (-49) (-17) 1024)))),by decide +kernel⟩

private theorem cover25p37 : Certified face25.2 face25.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.box (-15) (-1) 256) (.split (.box (-27) (-7) 512) (.box (-27) (-5) 512) (.split (.box (-51) (-15) 1024) (.box (-51) (-13) 1024) (.box (-49) (-15) 1024) (.box (-49) (-13) 1024)) (.split (.box (-51) (-11) 1024) (.box (-51) (-9) 1024) (.box (-49) (-11) 1024) (.box (-49) (-9) 1024))) (.split (.box (-27) (-3) 512) (.box (-27) (-1) 512) (.box (-25) (-3) 512) (.box (-25) (-1) 512))),by decide +kernel⟩

private theorem cover25p38 : Certified face25.2 face25.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.split (.box (-47) (-19) 1024) (.box (-47) (-17) 1024) (.box (-45) (-19) 1024) (.box (-45) (-17) 1024)) (.box (-21) (-11) 512) (.box (-21) (-9) 512)) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover25p40 : Certified face25.2 face25.1 (-11) (-3) 256 :=
  ⟨(.split (.split (.box (-47) (-15) 1024) (.box (-47) (-13) 1024) (.box (-45) (-15) 1024) (.box (-45) (-13) 1024)) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.split (.box (-43) (-15) 1024) (.split (.box (-87) (-27) 2048) (.box (-87) (-25) 2048) (.box (-85) (-27) 2048) (.box (-85) (-25) 2048)) (.box (-41) (-15) 1024) (.split (.box (-83) (-27) 2048) (.box (-83) (-25) 2048) (.box (-81) (-27) 2048) (.box (-81) (-25) 2048))) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.split (.box (-83) (-23) 2048) (.box (-83) (-21) 2048) (.box (-81) (-23) 2048) (.box (-81) (-21) 2048)) (.box (-41) (-9) 1024))),by decide +kernel⟩

private theorem cover25p41 : Certified face25.2 face25.1 (-11) (-1) 256 :=
  ⟨(.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)),by decide +kernel⟩

private theorem cover25p43 : Certified face25.2 face25.1 (-19) (-7) 512 :=
  ⟨(.split (.box (-39) (-15) 1024) (.split (.box (-79) (-27) 2048) (.box (-79) (-25) 2048) (.box (-77) (-27) 2048) (.box (-77) (-25) 2048)) (.box (-37) (-15) 1024) (.split (.box (-75) (-27) 2048) (.box (-75) (-25) 2048) (.box (-73) (-27) 2048) (.box (-73) (-25) 2048))),by decide +kernel⟩

private theorem cover25p44 : Certified face25.2 face25.1 (-19) (-5) 512 :=
  ⟨(.split (.split (.box (-79) (-23) 2048) (.box (-79) (-21) 2048) (.box (-77) (-23) 2048) (.box (-77) (-21) 2048)) (.box (-39) (-9) 1024) (.split (.box (-75) (-23) 2048) (.box (-75) (-21) 2048) (.split (.box (-147) (-47) 4096) (.box (-147) (-45) 4096) (.box (-145) (-47) 4096) (.box (-145) (-45) 4096)) (.split (.box (-147) (-43) 4096) (.box (-147) (-41) 4096) (.box (-145) (-43) 4096) (.box (-145) (-41) 4096))) (.box (-37) (-9) 1024)),by decide +kernel⟩

private theorem cover25p45 : Certified face25.2 face25.1 (-17) (-7) 512 :=
  ⟨(.split (.box (-35) (-15) 1024) (.split (.box (-71) (-27) 2048) (.box (-71) (-25) 2048) (.box (-69) (-27) 2048) (.box (-69) (-25) 2048)) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)),by decide +kernel⟩

private theorem cover25p47 : Certified face25.2 face25.1 (-35) (-11) 1024 :=
  ⟨(.split (.split (.box (-143) (-47) 4096) (.box (-143) (-45) 4096) (.box (-141) (-47) 4096) (.box (-141) (-45) 4096)) (.split (.box (-143) (-43) 4096) (.box (-143) (-41) 4096) (.box (-141) (-43) 4096) (.box (-141) (-41) 4096)) (.split (.box (-139) (-47) 4096) (.box (-139) (-45) 4096) (.box (-137) (-47) 4096) (.box (-137) (-45) 4096)) (.split (.box (-139) (-43) 4096) (.box (-139) (-41) 4096) (.box (-137) (-43) 4096) (.box (-137) (-41) 4096))),by decide +kernel⟩

private theorem cover25p48 : Certified face25.2 face25.1 (-35) (-9) 1024 :=
  ⟨(.split (.box (-71) (-19) 2048) (.box (-71) (-17) 2048) (.box (-69) (-19) 2048) (.box (-69) (-17) 2048)),by decide +kernel⟩

private theorem cover25p49 : Certified face25.2 face25.1 (-33) (-11) 1024 :=
  ⟨(.split (.split (.box (-135) (-47) 4096) (.box (-135) (-45) 4096) (.box (-133) (-47) 4096) (.box (-133) (-45) 4096)) (.split (.box (-135) (-43) 4096) (.box (-135) (-41) 4096) (.split (.box (-267) (-87) 8192) (.box (-267) (-85) 8192) (.box (-265) (-87) 8192) (.box (-265) (-85) 8192)) (.box (-133) (-41) 4096)) (.box (-65) (-23) 2048) (.split (.split (.box (-263) (-87) 8192) (.box (-263) (-85) 8192) (.box (-261) (-87) 8192) (.box (-261) (-85) 8192)) (.box (-131) (-41) 4096) (.box (-129) (-43) 4096) (.split (.box (-259) (-83) 8192) (.box (-259) (-81) 8192) (.box (-257) (-83) 8192) (.box (-257) (-81) 8192)))),by decide +kernel⟩

private theorem cover25p50 : Certified face25.2 face25.1 (-33) (-9) 1024 :=
  ⟨(.split (.split (.box (-135) (-39) 4096) (.box (-135) (-37) 4096) (.box (-133) (-39) 4096) (.box (-133) (-37) 4096)) (.box (-67) (-17) 2048) (.split (.box (-131) (-39) 4096) (.box (-131) (-37) 4096) (.split (.box (-259) (-79) 8192) (.box (-259) (-77) 8192) (.box (-257) (-79) 8192) (.box (-257) (-77) 8192)) (.box (-129) (-37) 4096)) (.box (-65) (-17) 2048)),by decide +kernel⟩

private theorem cover25d46 : Certified face25.2 face25.1 (-17) (-5) 512 :=
  merge (-17) (-5) 512 cover25p47 cover25p48 cover25p49 cover25p50

private theorem cover25d42 : Certified face25.2 face25.1 (-9) (-3) 256 :=
  merge (-9) (-3) 256 cover25p43 cover25p44 cover25p45 cover25d46

private theorem cover25p51 : Certified face25.2 face25.1 (-9) (-1) 256 :=
  ⟨(.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover25d39 : Certified face25.2 face25.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover25p40 cover25p41 cover25d42 cover25p51

private theorem cover25d35 : Certified face25.2 face25.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover25p36 cover25p37 cover25p38 cover25d39

private theorem cover25p52 : Certified face25.2 face25.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover25p54 : Certified face25.2 face25.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover25p57 : Certified face25.2 face25.1 (-15) (-7) 512 :=
  ⟨(.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)),by decide +kernel⟩

private theorem cover25p60 : Certified face25.2 face25.1 (-63) (-23) 2048 :=
  ⟨(.box (-63) (-23) 2048),by decide +kernel⟩

private theorem cover25p61 : Certified face25.2 face25.1 (-63) (-21) 2048 :=
  ⟨(.split (.box (-127) (-43) 4096) (.split (.box (-255) (-83) 8192) (.box (-255) (-81) 8192) (.box (-253) (-83) 8192) (.split (.box (-507) (-163) 16384) (.box (-507) (-161) 16384) (.box (-505) (-163) 16384) (.box (-505) (-161) 16384))) (.box (-125) (-43) 4096) (.split (.box (-251) (-83) 8192) (.split (.box (-503) (-163) 16384) (.box (-503) (-161) 16384) (.box (-501) (-163) 16384) (.split (.box (-1003) (-323) 32768) (.box (-1003) (-321) 32768) (.box (-1001) (-323) 32768) (.box (-1001) (-321) 32768))) (.box (-249) (-83) 8192) (.split (.box (-499) (-163) 16384) (.split (.box (-999) (-323) 32768) (.box (-999) (-321) 32768) (.box (-997) (-323) 32768) (.box (-997) (-321) 32768)) (.box (-497) (-163) 16384) (.split (.box (-995) (-323) 32768) (.box (-995) (-321) 32768) (.box (-993) (-323) 32768) (.box (-993) (-321) 32768))))),by decide +kernel⟩

private theorem cover25p62 : Certified face25.2 face25.1 (-61) (-23) 2048 :=
  ⟨(.box (-61) (-23) 2048),by decide +kernel⟩

private theorem cover25p63 : Certified face25.2 face25.1 (-61) (-21) 2048 :=
  ⟨(.split (.box (-123) (-43) 4096) (.split (.box (-247) (-83) 8192) (.split (.box (-495) (-163) 16384) (.split (.box (-991) (-323) 32768) (.box (-991) (-321) 32768) (.box (-989) (-323) 32768) (.box (-989) (-321) 32768)) (.box (-493) (-163) 16384) (.split (.box (-987) (-323) 32768) (.box (-987) (-321) 32768) (.box (-985) (-323) 32768) (.box (-985) (-321) 32768))) (.box (-245) (-83) 8192) (.split (.box (-491) (-163) 16384) (.box (-491) (-161) 16384) (.box (-489) (-163) 16384) (.box (-489) (-161) 16384))) (.box (-121) (-43) 4096) (.split (.box (-243) (-83) 8192) (.split (.box (-487) (-163) 16384) (.box (-487) (-161) 16384) (.box (-485) (-163) 16384) (.box (-485) (-161) 16384)) (.box (-241) (-83) 8192) (.box (-241) (-81) 8192))),by decide +kernel⟩

private theorem cover25d59 : Certified face25.2 face25.1 (-31) (-11) 1024 :=
  merge (-31) (-11) 1024 cover25p60 cover25p61 cover25p62 cover25p63

private theorem cover25p65 : Certified face25.2 face25.1 (-63) (-19) 2048 :=
  ⟨(.split (.split (.box (-255) (-79) 8192) (.box (-255) (-77) 8192) (.split (.box (-507) (-159) 16384) (.box (-507) (-157) 16384) (.box (-505) (-159) 16384) (.box (-505) (-157) 16384)) (.box (-253) (-77) 8192)) (.box (-127) (-37) 4096) (.split (.split (.box (-503) (-159) 16384) (.box (-503) (-157) 16384) (.split (.box (-1003) (-319) 32768) (.box (-1003) (-317) 32768) (.box (-1001) (-319) 32768) (.box (-1001) (-317) 32768)) (.box (-501) (-157) 16384)) (.box (-251) (-77) 8192) (.split (.split (.box (-999) (-319) 32768) (.box (-999) (-317) 32768) (.box (-997) (-319) 32768) (.box (-997) (-317) 32768)) (.box (-499) (-157) 16384) (.split (.box (-995) (-319) 32768) (.box (-995) (-317) 32768) (.box (-993) (-319) 32768) (.box (-993) (-317) 32768)) (.box (-497) (-157) 16384)) (.box (-249) (-77) 8192)) (.box (-125) (-37) 4096)),by decide +kernel⟩

private theorem cover25p66 : Certified face25.2 face25.1 (-63) (-17) 2048 :=
  ⟨(.box (-63) (-17) 2048),by decide +kernel⟩

private theorem cover25p70 : Certified face25.2 face25.1 (-495) (-159) 16384 :=
  ⟨(.split (.box (-991) (-319) 32768) (.box (-991) (-317) 32768) (.split (.box (-1979) (-639) 65536) (.box (-1979) (-637) 65536) (.box (-1977) (-639) 65536) (.box (-1977) (-637) 65536)) (.split (.box (-1979) (-635) 65536) (.box (-1979) (-633) 65536) (.box (-1977) (-635) 65536) (.box (-1977) (-633) 65536))),by decide +kernel⟩

private theorem cover25p71 : Certified face25.2 face25.1 (-495) (-157) 16384 :=
  ⟨(.box (-495) (-157) 16384),by decide +kernel⟩

private theorem cover25p73 : Certified face25.2 face25.1 (-987) (-319) 32768 :=
  ⟨(.split (.box (-1975) (-639) 65536) (.box (-1975) (-637) 65536) (.box (-1973) (-639) 65536) (.split (.box (-3947) (-1275) 131072) (.box (-3947) (-1273) 131072) (.box (-3945) (-1275) 131072) (.box (-3945) (-1273) 131072))),by decide +kernel⟩

private theorem cover25p74 : Certified face25.2 face25.1 (-987) (-317) 32768 :=
  ⟨(.split (.box (-1975) (-635) 65536) (.box (-1975) (-633) 65536) (.split (.box (-3947) (-1271) 131072) (.box (-3947) (-1269) 131072) (.box (-3945) (-1271) 131072) (.box (-3945) (-1269) 131072)) (.box (-1973) (-633) 65536)),by decide +kernel⟩

private theorem cover25p75 : Certified face25.2 face25.1 (-985) (-319) 32768 :=
  ⟨(.split (.box (-1971) (-639) 65536) (.split (.box (-3943) (-1275) 131072) (.box (-3943) (-1273) 131072) (.box (-3941) (-1275) 131072) (.box (-3941) (-1273) 131072)) (.box (-1969) (-639) 65536) (.split (.box (-3939) (-1275) 131072) (.box (-3939) (-1273) 131072) (.box (-3937) (-1275) 131072) (.box (-3937) (-1273) 131072))),by decide +kernel⟩

private theorem cover25p76 : Certified face25.2 face25.1 (-985) (-317) 32768 :=
  ⟨(.split (.split (.box (-3943) (-1271) 131072) (.box (-3943) (-1269) 131072) (.box (-3941) (-1271) 131072) (.box (-3941) (-1269) 131072)) (.box (-1971) (-633) 65536) (.split (.box (-3939) (-1271) 131072) (.box (-3939) (-1269) 131072) (.box (-3937) (-1271) 131072) (.box (-3937) (-1269) 131072)) (.box (-1969) (-633) 65536)),by decide +kernel⟩

private theorem cover25d72 : Certified face25.2 face25.1 (-493) (-159) 16384 :=
  merge (-493) (-159) 16384 cover25p73 cover25p74 cover25p75 cover25p76

private theorem cover25p77 : Certified face25.2 face25.1 (-493) (-157) 16384 :=
  ⟨(.split (.box (-987) (-315) 32768) (.box (-987) (-313) 32768) (.box (-985) (-315) 32768) (.box (-985) (-313) 32768)),by decide +kernel⟩

private theorem cover25d69 : Certified face25.2 face25.1 (-247) (-79) 8192 :=
  merge (-247) (-79) 8192 cover25p70 cover25p71 cover25d72 cover25p77

private theorem cover25p78 : Certified face25.2 face25.1 (-247) (-77) 8192 :=
  ⟨(.box (-247) (-77) 8192),by decide +kernel⟩

private theorem cover25p81 : Certified face25.2 face25.1 (-983) (-319) 32768 :=
  ⟨(.split (.box (-1967) (-639) 65536) (.split (.box (-3935) (-1275) 131072) (.box (-3935) (-1273) 131072) (.box (-3933) (-1275) 131072) (.box (-3933) (-1273) 131072)) (.box (-1965) (-639) 65536) (.box (-1965) (-637) 65536)),by decide +kernel⟩

private theorem cover25p82 : Certified face25.2 face25.1 (-983) (-317) 32768 :=
  ⟨(.split (.split (.box (-3935) (-1271) 131072) (.box (-3935) (-1269) 131072) (.split (.box (-7867) (-2543) 262144) (.box (-7867) (-2541) 262144) (.box (-7865) (-2543) 262144) (.box (-7865) (-2541) 262144)) (.split (.box (-7867) (-2539) 262144) (.box (-7867) (-2537) 262144) (.box (-7865) (-2539) 262144) (.box (-7865) (-2537) 262144))) (.box (-1967) (-633) 65536) (.split (.split (.box (-7863) (-2543) 262144) (.box (-7863) (-2541) 262144) (.box (-7861) (-2543) 262144) (.box (-7861) (-2541) 262144)) (.split (.box (-7863) (-2539) 262144) (.box (-7863) (-2537) 262144) (.box (-7861) (-2539) 262144) (.box (-7861) (-2537) 262144)) (.split (.box (-7859) (-2543) 262144) (.box (-7859) (-2541) 262144) (.box (-7857) (-2543) 262144) (.box (-7857) (-2541) 262144)) (.split (.box (-7859) (-2539) 262144) (.box (-7859) (-2537) 262144) (.box (-7857) (-2539) 262144) (.box (-7857) (-2537) 262144))) (.split (.box (-3931) (-1267) 131072) (.box (-3931) (-1265) 131072) (.box (-3929) (-1267) 131072) (.box (-3929) (-1265) 131072))),by decide +kernel⟩

private theorem cover25p83 : Certified face25.2 face25.1 (-981) (-319) 32768 :=
  ⟨(.split (.box (-1963) (-639) 65536) (.box (-1963) (-637) 65536) (.box (-1961) (-639) 65536) (.box (-1961) (-637) 65536)),by decide +kernel⟩

private theorem cover25p85 : Certified face25.2 face25.1 (-1963) (-635) 65536 :=
  ⟨(.split (.box (-3927) (-1271) 131072) (.box (-3927) (-1269) 131072) (.box (-3925) (-1271) 131072) (.split (.box (-7851) (-2539) 262144) (.box (-7851) (-2537) 262144) (.box (-7849) (-2539) 262144) (.box (-7849) (-2537) 262144))),by decide +kernel⟩

private theorem cover25p86 : Certified face25.2 face25.1 (-1963) (-633) 65536 :=
  ⟨(.split (.box (-3927) (-1267) 131072) (.box (-3927) (-1265) 131072) (.split (.box (-7851) (-2535) 262144) (.box (-7851) (-2533) 262144) (.box (-7849) (-2535) 262144) (.box (-7849) (-2533) 262144)) (.box (-3925) (-1265) 131072)),by decide +kernel⟩

private theorem cover25p87 : Certified face25.2 face25.1 (-1961) (-635) 65536 :=
  ⟨(.split (.box (-3923) (-1271) 131072) (.split (.box (-7847) (-2539) 262144) (.box (-7847) (-2537) 262144) (.box (-7845) (-2539) 262144) (.box (-7845) (-2537) 262144)) (.box (-3921) (-1271) 131072) (.split (.box (-7843) (-2539) 262144) (.box (-7843) (-2537) 262144) (.box (-7841) (-2539) 262144) (.box (-7841) (-2537) 262144))),by decide +kernel⟩

private theorem cover25p88 : Certified face25.2 face25.1 (-1961) (-633) 65536 :=
  ⟨(.split (.split (.box (-7847) (-2535) 262144) (.box (-7847) (-2533) 262144) (.box (-7845) (-2535) 262144) (.box (-7845) (-2533) 262144)) (.box (-3923) (-1265) 131072) (.split (.box (-7843) (-2535) 262144) (.box (-7843) (-2533) 262144) (.box (-7841) (-2535) 262144) (.box (-7841) (-2533) 262144)) (.box (-3921) (-1265) 131072)),by decide +kernel⟩

private theorem cover25d84 : Certified face25.2 face25.1 (-981) (-317) 32768 :=
  merge (-981) (-317) 32768 cover25p85 cover25p86 cover25p87 cover25p88

private theorem cover25d80 : Certified face25.2 face25.1 (-491) (-159) 16384 :=
  merge (-491) (-159) 16384 cover25p81 cover25p82 cover25p83 cover25d84

private theorem cover25p89 : Certified face25.2 face25.1 (-491) (-157) 16384 :=
  ⟨(.split (.box (-983) (-315) 32768) (.box (-983) (-313) 32768) (.split (.box (-1963) (-631) 65536) (.box (-1963) (-629) 65536) (.box (-1961) (-631) 65536) (.box (-1961) (-629) 65536)) (.box (-981) (-313) 32768)),by decide +kernel⟩

private theorem cover25p90 : Certified face25.2 face25.1 (-489) (-159) 16384 :=
  ⟨(.split (.box (-979) (-319) 32768) (.split (.split (.box (-3919) (-1271) 131072) (.box (-3919) (-1269) 131072) (.box (-3917) (-1271) 131072) (.box (-3917) (-1269) 131072)) (.split (.box (-3919) (-1267) 131072) (.box (-3919) (-1265) 131072) (.box (-3917) (-1267) 131072) (.box (-3917) (-1265) 131072)) (.split (.box (-3915) (-1271) 131072) (.box (-3915) (-1269) 131072) (.box (-3913) (-1271) 131072) (.box (-3913) (-1269) 131072)) (.split (.box (-3915) (-1267) 131072) (.box (-3915) (-1265) 131072) (.box (-3913) (-1267) 131072) (.box (-3913) (-1265) 131072))) (.box (-977) (-319) 32768) (.split (.box (-1955) (-635) 65536) (.box (-1955) (-633) 65536) (.box (-1953) (-635) 65536) (.box (-1953) (-633) 65536))),by decide +kernel⟩

private theorem cover25p91 : Certified face25.2 face25.1 (-489) (-157) 16384 :=
  ⟨(.split (.split (.box (-1959) (-631) 65536) (.box (-1959) (-629) 65536) (.box (-1957) (-631) 65536) (.box (-1957) (-629) 65536)) (.box (-979) (-313) 32768) (.split (.box (-1955) (-631) 65536) (.box (-1955) (-629) 65536) (.box (-1953) (-631) 65536) (.box (-1953) (-629) 65536)) (.box (-977) (-313) 32768)),by decide +kernel⟩

private theorem cover25d79 : Certified face25.2 face25.1 (-245) (-79) 8192 :=
  merge (-245) (-79) 8192 cover25d80 cover25p89 cover25p90 cover25p91

private theorem cover25p92 : Certified face25.2 face25.1 (-245) (-77) 8192 :=
  ⟨(.box (-245) (-77) 8192),by decide +kernel⟩

private theorem cover25d68 : Certified face25.2 face25.1 (-123) (-39) 4096 :=
  merge (-123) (-39) 4096 cover25d69 cover25p78 cover25d79 cover25p92

private theorem cover25p93 : Certified face25.2 face25.1 (-123) (-37) 4096 :=
  ⟨(.box (-123) (-37) 4096),by decide +kernel⟩

private theorem cover25p95 : Certified face25.2 face25.1 (-243) (-79) 8192 :=
  ⟨(.split (.split (.box (-975) (-319) 32768) (.split (.box (-1951) (-635) 65536) (.box (-1951) (-633) 65536) (.box (-1949) (-635) 65536) (.box (-1949) (-633) 65536)) (.box (-973) (-319) 32768) (.split (.box (-1947) (-635) 65536) (.box (-1947) (-633) 65536) (.box (-1945) (-635) 65536) (.box (-1945) (-633) 65536))) (.split (.split (.box (-1951) (-631) 65536) (.box (-1951) (-629) 65536) (.box (-1949) (-631) 65536) (.box (-1949) (-629) 65536)) (.box (-975) (-313) 32768) (.split (.box (-1947) (-631) 65536) (.box (-1947) (-629) 65536) (.box (-1945) (-631) 65536) (.box (-1945) (-629) 65536)) (.box (-973) (-313) 32768)) (.split (.box (-971) (-319) 32768) (.box (-971) (-317) 32768) (.box (-969) (-319) 32768) (.box (-969) (-317) 32768)) (.split (.box (-971) (-315) 32768) (.box (-971) (-313) 32768) (.box (-969) (-315) 32768) (.box (-969) (-313) 32768))),by decide +kernel⟩

private theorem cover25p96 : Certified face25.2 face25.1 (-243) (-77) 8192 :=
  ⟨(.split (.box (-487) (-155) 16384) (.box (-487) (-153) 16384) (.box (-485) (-155) 16384) (.box (-485) (-153) 16384)),by decide +kernel⟩

private theorem cover25p97 : Certified face25.2 face25.1 (-241) (-79) 8192 :=
  ⟨(.split (.split (.box (-967) (-319) 32768) (.box (-967) (-317) 32768) (.box (-965) (-319) 32768) (.box (-965) (-317) 32768)) (.split (.box (-967) (-315) 32768) (.box (-967) (-313) 32768) (.box (-965) (-315) 32768) (.box (-965) (-313) 32768)) (.box (-481) (-159) 16384) (.box (-481) (-157) 16384)),by decide +kernel⟩

private theorem cover25p98 : Certified face25.2 face25.1 (-241) (-77) 8192 :=
  ⟨(.split (.box (-483) (-155) 16384) (.box (-483) (-153) 16384) (.box (-481) (-155) 16384) (.box (-481) (-153) 16384)),by decide +kernel⟩

private theorem cover25d94 : Certified face25.2 face25.1 (-121) (-39) 4096 :=
  merge (-121) (-39) 4096 cover25p95 cover25p96 cover25p97 cover25p98

private theorem cover25p99 : Certified face25.2 face25.1 (-121) (-37) 4096 :=
  ⟨(.box (-121) (-37) 4096),by decide +kernel⟩

private theorem cover25d67 : Certified face25.2 face25.1 (-61) (-19) 2048 :=
  merge (-61) (-19) 2048 cover25d68 cover25p93 cover25d94 cover25p99

private theorem cover25p100 : Certified face25.2 face25.1 (-61) (-17) 2048 :=
  ⟨(.box (-61) (-17) 2048),by decide +kernel⟩

private theorem cover25d64 : Certified face25.2 face25.1 (-31) (-9) 1024 :=
  merge (-31) (-9) 1024 cover25p65 cover25p66 cover25d67 cover25p100

private theorem cover25p101 : Certified face25.2 face25.1 (-29) (-11) 1024 :=
  ⟨(.split (.box (-59) (-23) 2048) (.split (.box (-119) (-43) 4096) (.split (.box (-239) (-83) 8192) (.box (-239) (-81) 8192) (.box (-237) (-83) 8192) (.box (-237) (-81) 8192)) (.box (-117) (-43) 4096) (.box (-117) (-41) 4096)) (.box (-57) (-23) 2048) (.split (.box (-115) (-43) 4096) (.box (-115) (-41) 4096) (.box (-113) (-43) 4096) (.box (-113) (-41) 4096))),by decide +kernel⟩

private theorem cover25p103 : Certified face25.2 face25.1 (-59) (-19) 2048 :=
  ⟨(.split (.split (.split (.box (-479) (-159) 16384) (.box (-479) (-157) 16384) (.box (-477) (-159) 16384) (.box (-477) (-157) 16384)) (.split (.box (-479) (-155) 16384) (.box (-479) (-153) 16384) (.box (-477) (-155) 16384) (.box (-477) (-153) 16384)) (.split (.box (-475) (-159) 16384) (.box (-475) (-157) 16384) (.box (-473) (-159) 16384) (.box (-473) (-157) 16384)) (.split (.box (-475) (-155) 16384) (.box (-475) (-153) 16384) (.box (-473) (-155) 16384) (.box (-473) (-153) 16384))) (.split (.box (-239) (-75) 8192) (.box (-239) (-73) 8192) (.box (-237) (-75) 8192) (.box (-237) (-73) 8192)) (.split (.box (-235) (-79) 8192) (.box (-235) (-77) 8192) (.box (-233) (-79) 8192) (.box (-233) (-77) 8192)) (.split (.box (-235) (-75) 8192) (.box (-235) (-73) 8192) (.box (-233) (-75) 8192) (.box (-233) (-73) 8192))),by decide +kernel⟩

private theorem cover25p104 : Certified face25.2 face25.1 (-59) (-17) 2048 :=
  ⟨(.box (-59) (-17) 2048),by decide +kernel⟩

private theorem cover25p105 : Certified face25.2 face25.1 (-57) (-19) 2048 :=
  ⟨(.split (.split (.box (-231) (-79) 8192) (.box (-231) (-77) 8192) (.box (-229) (-79) 8192) (.box (-229) (-77) 8192)) (.split (.box (-231) (-75) 8192) (.box (-231) (-73) 8192) (.box (-229) (-75) 8192) (.box (-229) (-73) 8192)) (.split (.box (-227) (-79) 8192) (.box (-227) (-77) 8192) (.box (-225) (-79) 8192) (.box (-225) (-77) 8192)) (.split (.box (-227) (-75) 8192) (.box (-227) (-73) 8192) (.box (-225) (-75) 8192) (.box (-225) (-73) 8192))),by decide +kernel⟩

private theorem cover25p106 : Certified face25.2 face25.1 (-57) (-17) 2048 :=
  ⟨(.split (.box (-115) (-35) 4096) (.box (-115) (-33) 4096) (.box (-113) (-35) 4096) (.box (-113) (-33) 4096)),by decide +kernel⟩

private theorem cover25d102 : Certified face25.2 face25.1 (-29) (-9) 1024 :=
  merge (-29) (-9) 1024 cover25p103 cover25p104 cover25p105 cover25p106

private theorem cover25d58 : Certified face25.2 face25.1 (-15) (-5) 512 :=
  merge (-15) (-5) 512 cover25d59 cover25d64 cover25p101 cover25d102

private theorem cover25p107 : Certified face25.2 face25.1 (-13) (-7) 512 :=
  ⟨(.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)),by decide +kernel⟩

private theorem cover25p109 : Certified face25.2 face25.1 (-27) (-11) 1024 :=
  ⟨(.split (.box (-55) (-23) 2048) (.box (-55) (-21) 2048) (.box (-53) (-23) 2048) (.box (-53) (-21) 2048)),by decide +kernel⟩

private theorem cover25p110 : Certified face25.2 face25.1 (-27) (-9) 1024 :=
  ⟨(.split (.split (.box (-111) (-39) 4096) (.box (-111) (-37) 4096) (.box (-109) (-39) 4096) (.box (-109) (-37) 4096)) (.split (.box (-111) (-35) 4096) (.box (-111) (-33) 4096) (.box (-109) (-35) 4096) (.box (-109) (-33) 4096)) (.split (.box (-107) (-39) 4096) (.box (-107) (-37) 4096) (.box (-105) (-39) 4096) (.box (-105) (-37) 4096)) (.split (.box (-107) (-35) 4096) (.box (-107) (-33) 4096) (.box (-105) (-35) 4096) (.box (-105) (-33) 4096))),by decide +kernel⟩

private theorem cover25p111 : Certified face25.2 face25.1 (-25) (-11) 1024 :=
  ⟨(.split (.box (-51) (-23) 2048) (.box (-51) (-21) 2048) (.box (-49) (-23) 2048) (.box (-49) (-21) 2048)),by decide +kernel⟩

private theorem cover25p112 : Certified face25.2 face25.1 (-25) (-9) 1024 :=
  ⟨(.split (.split (.box (-103) (-39) 4096) (.box (-103) (-37) 4096) (.box (-101) (-39) 4096) (.box (-101) (-37) 4096)) (.split (.box (-103) (-35) 4096) (.box (-103) (-33) 4096) (.box (-101) (-35) 4096) (.box (-101) (-33) 4096)) (.box (-49) (-19) 2048) (.box (-49) (-17) 2048)),by decide +kernel⟩

private theorem cover25d108 : Certified face25.2 face25.1 (-13) (-5) 512 :=
  merge (-13) (-5) 512 cover25p109 cover25p110 cover25p111 cover25p112

private theorem cover25d56 : Certified face25.2 face25.1 (-7) (-3) 256 :=
  merge (-7) (-3) 256 cover25p57 cover25d58 cover25p107 cover25d108

private theorem cover25p113 : Certified face25.2 face25.1 (-7) (-1) 256 :=
  ⟨(.split (.split (.box (-31) (-7) 1024) (.box (-31) (-5) 1024) (.box (-29) (-7) 1024) (.box (-29) (-5) 1024)) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.split (.box (-51) (-15) 2048) (.box (-51) (-13) 2048) (.box (-49) (-15) 2048) (.box (-49) (-13) 2048)) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover25p114 : Certified face25.2 face25.1 (-5) (-3) 256 :=
  ⟨(.split (.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)) (.split (.box (-23) (-11) 1024) (.split (.box (-47) (-19) 2048) (.box (-47) (-17) 2048) (.box (-45) (-19) 2048) (.box (-45) (-17) 2048)) (.box (-21) (-11) 1024) (.split (.box (-43) (-19) 2048) (.box (-43) (-17) 2048) (.box (-41) (-19) 2048) (.box (-41) (-17) 2048))) (.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)) (.split (.box (-19) (-11) 1024) (.split (.box (-39) (-19) 2048) (.box (-39) (-17) 2048) (.box (-37) (-19) 2048) (.box (-37) (-17) 2048)) (.box (-17) (-11) 1024) (.box (-17) (-9) 1024))),by decide +kernel⟩

private theorem cover25p115 : Certified face25.2 face25.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.split (.box (-47) (-15) 2048) (.box (-47) (-13) 2048) (.box (-45) (-15) 2048) (.box (-45) (-13) 2048)) (.box (-23) (-5) 1024) (.split (.box (-43) (-15) 2048) (.box (-43) (-13) 2048) (.box (-41) (-15) 2048) (.box (-41) (-13) 2048)) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.box (-17) (-7) 1024) (.box (-17) (-5) 1024)) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem cover25d55 : Certified face25.2 face25.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover25d56 cover25p113 cover25p114 cover25p115

private theorem cover25p116 : Certified face25.2 face25.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover25p118 : Certified face25.2 face25.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.box (-15) (-9) 1024) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover25p119 : Certified face25.2 face25.1 (-3) (-1) 256 :=
  ⟨(.split (.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)) (.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem cover25p120 : Certified face25.2 face25.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover25p122 : Certified face25.2 face25.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover25p123 : Certified face25.2 face25.1 (-3) (-1) 512 :=
  ⟨(.split (.split (.box (-15) (-7) 2048) (.box (-15) (-5) 2048) (.box (-13) (-7) 2048) (.box (-13) (-5) 2048)) (.split (.box (-15) (-3) 2048) (.box (-15) (-1) 2048) (.box (-13) (-3) 2048) (.box (-13) (-1) 2048)) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.box (-19) (-9) 4096) (.box (-17) (-11) 4096) (.box (-17) (-9) 4096))) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.box (-9) (-3) 2048) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover25p124 : Certified face25.2 face25.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover25p126 : Certified face25.2 face25.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.split (.box (-31) (-19) 8192) (.box (-31) (-17) 8192) (.box (-29) (-19) 8192) (.box (-29) (-17) 8192)) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.box (-5) (-5) 2048)),by decide +kernel⟩

private theorem cover25p128 : Certified face25.2 face25.1 (-7) (-3) 2048 :=
  ⟨(.split (.split (.box (-31) (-15) 8192) (.box (-31) (-13) 8192) (.box (-29) (-15) 8192) (.box (-29) (-13) 8192)) (.box (-15) (-5) 4096) (.split (.box (-27) (-15) 8192) (.box (-27) (-13) 8192) (.box (-25) (-15) 8192) (.box (-25) (-13) 8192)) (.split (.box (-27) (-11) 8192) (.box (-27) (-9) 8192) (.box (-25) (-11) 8192) (.box (-25) (-9) 8192))),by decide +kernel⟩

private theorem cover25p129 : Certified face25.2 face25.1 (-7) (-1) 2048 :=
  ⟨(.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)),by decide +kernel⟩

private theorem cover25p130 : Certified face25.2 face25.1 (-5) (-3) 2048 :=
  ⟨(.split (.box (-11) (-7) 4096) (.split (.box (-23) (-11) 8192) (.box (-23) (-9) 8192) (.box (-21) (-11) 8192) (.box (-21) (-9) 8192)) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)),by decide +kernel⟩

private theorem cover25p131 : Certified face25.2 face25.1 (-5) (-1) 2048 :=
  ⟨(.split (.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.box (-21) (-7) 8192) (.box (-21) (-5) 8192)) (.box (-11) (-1) 4096) (.box (-9) (-3) 4096) (.split (.box (-19) (-3) 8192) (.box (-19) (-1) 8192) (.box (-17) (-3) 8192) (.box (-17) (-1) 8192))),by decide +kernel⟩

private theorem cover25d127 : Certified face25.2 face25.1 (-3) (-1) 1024 :=
  merge (-3) (-1) 1024 cover25p128 cover25p129 cover25p130 cover25p131

private theorem cover25p132 : Certified face25.2 face25.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover25p133 : Certified face25.2 face25.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover25d125 : Certified face25.2 face25.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover25p126 cover25d127 cover25p132 cover25p133

private theorem cover25d121 : Certified face25.2 face25.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover25p122 cover25p123 cover25p124 cover25d125

private theorem cover25d117 : Certified face25.2 face25.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover25p118 cover25p119 cover25p120 cover25d121

private theorem cover25d53 : Certified face25.2 face25.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover25p54 cover25d55 cover25p116 cover25d117

private theorem cover25d33 : Certified face25.2 face25.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover25p34 cover25d35 cover25p52 cover25d53

private theorem cover25d21 : Certified face25.2 face25.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover25p22 cover25d23 cover25p32 cover25d33

private theorem cover25d9 : Certified face25.2 face25.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover25p10 cover25d11 cover25p20 cover25d21

private theorem cover25d5 : Certified face25.2 face25.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover25p6 cover25p7 cover25p8 cover25d9

private theorem cover25d1 : Certified face25.2 face25.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover25p2 cover25p3 cover25p4 cover25d5

private theorem cover25p135 : Certified face25.2 face25.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover25p136 : Certified face25.2 face25.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover25p138 : Certified face25.2 face25.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.box (-9) 1 32) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover25p139 : Certified face25.2 face25.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover25p141 : Certified face25.2 face25.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.split (.box (-27) 1 128) (.box (-27) 3 128) (.box (-25) 1 128) (.box (-25) 3 128)) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover25p142 : Certified face25.2 face25.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover25p144 : Certified face25.2 face25.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover25p145 : Certified face25.2 face25.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover25p147 : Certified face25.2 face25.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)) (.split (.box (-11) 1 256) (.box (-11) 3 256) (.box (-9) 1 256) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))) (.split (.box (-11) 5 256) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.box (-9) 7 256))),by decide +kernel⟩

private theorem cover25p148 : Certified face25.2 face25.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover25p150 : Certified face25.2 face25.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.split (.box (-15) 5 512) (.box (-15) 7 512) (.box (-13) 5 512) (.box (-13) 7 512)) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.split (.box (-19) 13 1024) (.box (-19) 15 1024) (.box (-17) 13 1024) (.box (-17) 15 1024)))),by decide +kernel⟩

private theorem cover25p151 : Certified face25.2 face25.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover25p153 : Certified face25.2 face25.1 (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.split (.box (-15) 5 1024) (.box (-15) 7 1024) (.box (-13) 5 1024) (.box (-13) 7 1024)) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover25p154 : Certified face25.2 face25.1 (-3) 3 256 :=
  ⟨(.split (.split (.box (-15) 9 1024) (.box (-15) 11 1024) (.box (-13) 9 1024) (.box (-13) 11 1024)) (.split (.box (-15) 13 1024) (.box (-15) 15 1024) (.box (-13) 13 1024) (.box (-13) 15 1024)) (.split (.box (-11) 9 1024) (.box (-11) 11 1024) (.box (-9) 9 1024) (.box (-9) 11 1024)) (.split (.box (-11) 13 1024) (.box (-11) 15 1024) (.box (-9) 13 1024) (.box (-9) 15 1024))),by decide +kernel⟩

private theorem cover25p156 : Certified face25.2 face25.1 (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem cover25p157 : Certified face25.2 face25.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover25p159 : Certified face25.2 face25.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.split (.box (-19) 1 8192) (.box (-19) 3 8192) (.box (-17) 1 8192) (.box (-17) 3 8192)) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem cover25p160 : Certified face25.2 face25.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover25p161 : Certified face25.2 face25.1 (-1) 1 1024 :=
  ⟨(.split (.split (.box (-7) 1 4096) (.split (.box (-15) 5 8192) (.box (-15) 7 8192) (.box (-13) 5 8192) (.box (-13) 7 8192)) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.box (-5) 5 4096) (.box (-5) 7 4096)) (.split (.box (-3) 1 4096) (.box (-3) 3 4096) (.box (-1) 1 4096) (.box (-1) 3 4096)) (.split (.box (-3) 5 4096) (.box (-3) 7 4096) (.box (-1) 5 4096) (.box (-1) 7 4096))),by decide +kernel⟩

private theorem cover25p162 : Certified face25.2 face25.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.box (-3) 7 2048) (.split (.box (-3) 9 4096) (.box (-3) 11 4096) (.box (-1) 9 4096) (.box (-1) 11 4096)) (.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.box (-1) 13 4096) (.box (-1) 15 4096))),by decide +kernel⟩

private theorem cover25d158 : Certified face25.2 face25.1 (-1) 1 512 :=
  merge (-1) 1 512 cover25p159 cover25p160 cover25p161 cover25p162

private theorem cover25p163 : Certified face25.2 face25.1 (-1) 3 512 :=
  ⟨(.split (.split (.box (-7) 9 2048) (.box (-7) 11 2048) (.box (-5) 9 2048) (.box (-5) 11 2048)) (.box (-3) 7 1024) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover25d155 : Certified face25.2 face25.1 (-1) 1 256 :=
  merge (-1) 1 256 cover25p156 cover25p157 cover25d158 cover25p163

private theorem cover25p164 : Certified face25.2 face25.1 (-1) 3 256 :=
  ⟨(.split (.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)) (.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover25d152 : Certified face25.2 face25.1 (-1) 1 128 :=
  merge (-1) 1 128 cover25p153 cover25p154 cover25d155 cover25p164

private theorem cover25p166 : Certified face25.2 face25.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover25p167 : Certified face25.2 face25.1 (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem cover25p168 : Certified face25.2 face25.1 (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.split (.box (-3) 33 2048) (.box (-3) 35 2048) (.box (-1) 33 2048) (.box (-1) 35 2048)) (.split (.box (-3) 37 2048) (.box (-3) 39 2048) (.box (-1) 37 2048) (.box (-1) 39 2048))) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover25p169 : Certified face25.2 face25.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.split (.box (-3) 49 2048) (.box (-3) 51 2048) (.box (-1) 49 2048) (.box (-1) 51 2048)) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover25d165 : Certified face25.2 face25.1 (-1) 3 128 :=
  merge (-1) 3 128 cover25p166 cover25p167 cover25p168 cover25p169

private theorem cover25d149 : Certified face25.2 face25.1 (-1) 1 64 :=
  merge (-1) 1 64 cover25p150 cover25p151 cover25d152 cover25d165

private theorem cover25p170 : Certified face25.2 face25.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover25d146 : Certified face25.2 face25.1 (-1) 1 32 :=
  merge (-1) 1 32 cover25p147 cover25p148 cover25d149 cover25p170

private theorem cover25p171 : Certified face25.2 face25.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover25d143 : Certified face25.2 face25.1 (-1) 1 16 :=
  merge (-1) 1 16 cover25p144 cover25p145 cover25d146 cover25p171

private theorem cover25p172 : Certified face25.2 face25.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover25d140 : Certified face25.2 face25.1 (-1) 1 8 :=
  merge (-1) 1 8 cover25p141 cover25p142 cover25d143 cover25p172

private theorem cover25p173 : Certified face25.2 face25.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover25d137 : Certified face25.2 face25.1 (-1) 1 4 :=
  merge (-1) 1 4 cover25p138 cover25p139 cover25d140 cover25p173

private theorem cover25p174 : Certified face25.2 face25.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover25d134 : Certified face25.2 face25.1 (-1) 1 2 :=
  merge (-1) 1 2 cover25p135 cover25p136 cover25d137 cover25p174

private theorem cover25p176 : Certified face25.2 face25.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover25p178 : Certified face25.2 face25.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover25p180 : Certified face25.2 face25.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover25p182 : Certified face25.2 face25.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover25p183 : Certified face25.2 face25.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover25p184 : Certified face25.2 face25.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover25p185 : Certified face25.2 face25.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover25d181 : Certified face25.2 face25.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover25p182 cover25p183 cover25p184 cover25p185

private theorem cover25p186 : Certified face25.2 face25.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover25p187 : Certified face25.2 face25.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover25d179 : Certified face25.2 face25.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover25p180 cover25d181 cover25p186 cover25p187

private theorem cover25p188 : Certified face25.2 face25.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover25p189 : Certified face25.2 face25.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover25d177 : Certified face25.2 face25.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover25p178 cover25d179 cover25p188 cover25p189

private theorem cover25p190 : Certified face25.2 face25.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover25p191 : Certified face25.2 face25.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover25d175 : Certified face25.2 face25.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover25p176 cover25d177 cover25p190 cover25p191

private theorem cover25p200 : Certified face25.2 face25.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)) (.split (.box 1 13 4096) (.box 1 15 4096) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover25p202 : Certified face25.2 face25.1 1 5 1024 :=
  ⟨(.split (.split (.box 1 17 4096) (.box 1 19 4096) (.box 3 17 4096) (.box 3 19 4096)) (.split (.box 1 21 4096) (.box 1 23 4096) (.box 3 21 4096) (.box 3 23 4096)) (.box 3 9 2048) (.box 3 11 2048)),by decide +kernel⟩

private theorem cover25p203 : Certified face25.2 face25.1 1 7 1024 :=
  ⟨(.split (.split (.box 1 25 4096) (.box 1 27 4096) (.box 3 25 4096) (.box 3 27 4096)) (.split (.box 1 29 4096) (.box 1 31 4096) (.box 3 29 4096) (.box 3 31 4096)) (.split (.box 5 25 4096) (.box 5 27 4096) (.box 7 25 4096) (.box 7 27 4096)) (.split (.box 5 29 4096) (.box 5 31 4096) (.box 7 29 4096) (.box 7 31 4096))),by decide +kernel⟩

private theorem cover25p204 : Certified face25.2 face25.1 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem cover25p205 : Certified face25.2 face25.1 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem cover25d201 : Certified face25.2 face25.1 1 3 512 :=
  merge 1 3 512 cover25p202 cover25p203 cover25p204 cover25p205

private theorem cover25p206 : Certified face25.2 face25.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover25p207 : Certified face25.2 face25.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover25d199 : Certified face25.2 face25.1 1 1 256 :=
  merge 1 1 256 cover25p200 cover25d201 cover25p206 cover25p207

private theorem cover25p209 : Certified face25.2 face25.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)) (.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover25p210 : Certified face25.2 face25.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover25p211 : Certified face25.2 face25.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover25p212 : Certified face25.2 face25.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover25d208 : Certified face25.2 face25.1 1 3 256 :=
  merge 1 3 256 cover25p209 cover25p210 cover25p211 cover25p212

private theorem cover25p213 : Certified face25.2 face25.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover25p214 : Certified face25.2 face25.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover25d198 : Certified face25.2 face25.1 1 1 128 :=
  merge 1 1 128 cover25d199 cover25d208 cover25p213 cover25p214

private theorem cover25p217 : Certified face25.2 face25.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover25p218 : Certified face25.2 face25.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.split (.box 1 89 4096) (.box 1 91 4096) (.box 3 89 4096) (.box 3 91 4096)) (.split (.box 1 93 4096) (.box 1 95 4096) (.box 3 93 4096) (.box 3 95 4096)) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover25p219 : Certified face25.2 face25.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover25p220 : Certified face25.2 face25.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover25d216 : Certified face25.2 face25.1 1 5 256 :=
  merge 1 5 256 cover25p217 cover25p218 cover25p219 cover25p220

private theorem cover25p222 : Certified face25.2 face25.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover25p223 : Certified face25.2 face25.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover25p224 : Certified face25.2 face25.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover25p225 : Certified face25.2 face25.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover25d221 : Certified face25.2 face25.1 1 7 256 :=
  merge 1 7 256 cover25p222 cover25p223 cover25p224 cover25p225

private theorem cover25p226 : Certified face25.2 face25.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover25p227 : Certified face25.2 face25.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover25d215 : Certified face25.2 face25.1 1 3 128 :=
  merge 1 3 128 cover25d216 cover25d221 cover25p226 cover25p227

private theorem cover25p228 : Certified face25.2 face25.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover25p229 : Certified face25.2 face25.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover25d197 : Certified face25.2 face25.1 1 1 64 :=
  merge 1 1 64 cover25d198 cover25d215 cover25p228 cover25p229

private theorem cover25p230 : Certified face25.2 face25.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover25p231 : Certified face25.2 face25.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover25p232 : Certified face25.2 face25.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover25d196 : Certified face25.2 face25.1 1 1 32 :=
  merge 1 1 32 cover25d197 cover25p230 cover25p231 cover25p232

private theorem cover25p233 : Certified face25.2 face25.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover25p234 : Certified face25.2 face25.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover25p235 : Certified face25.2 face25.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover25d195 : Certified face25.2 face25.1 1 1 16 :=
  merge 1 1 16 cover25d196 cover25p233 cover25p234 cover25p235

private theorem cover25p236 : Certified face25.2 face25.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover25p237 : Certified face25.2 face25.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover25p238 : Certified face25.2 face25.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover25d194 : Certified face25.2 face25.1 1 1 8 :=
  merge 1 1 8 cover25d195 cover25p236 cover25p237 cover25p238

private theorem cover25p239 : Certified face25.2 face25.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover25p240 : Certified face25.2 face25.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover25p241 : Certified face25.2 face25.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover25d193 : Certified face25.2 face25.1 1 1 4 :=
  merge 1 1 4 cover25d194 cover25p239 cover25p240 cover25p241

private theorem cover25p242 : Certified face25.2 face25.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover25p243 : Certified face25.2 face25.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover25p244 : Certified face25.2 face25.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover25d192 : Certified face25.2 face25.1 1 1 2 :=
  merge 1 1 2 cover25d193 cover25p242 cover25p243 cover25p244

private theorem cover25d0 : Certified face25.2 face25.1 0 0 1 :=
  merge 0 0 1 cover25d1 cover25d134 cover25d175 cover25d192

theorem cover25 : Certified face25.2 face25.1 0 0 1 := cover25d0

end Page.Affine.Box
