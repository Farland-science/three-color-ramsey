module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover14p2 : Certified face14.2 face14.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover14p3 : Certified face14.2 face14.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover14p4 : Certified face14.2 face14.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover14p6 : Certified face14.2 face14.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover14p7 : Certified face14.2 face14.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover14p8 : Certified face14.2 face14.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover14p10 : Certified face14.2 face14.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover14p12 : Certified face14.2 face14.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.split (.box (-27) (-15) 128) (.box (-27) (-13) 128) (.box (-25) (-15) 128) (.box (-25) (-13) 128)) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover14p13 : Certified face14.2 face14.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover14p14 : Certified face14.2 face14.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover14p15 : Certified face14.2 face14.1 (-5) (-1) 32 :=
  ⟨(.split (.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.split (.box (-43) (-11) 256) (.box (-43) (-9) 256) (.box (-41) (-11) 256) (.box (-41) (-9) 256))) (.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)) (.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))) (.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128))),by decide +kernel⟩

private theorem cover14d11 : Certified face14.2 face14.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover14p12 cover14p13 cover14p14 cover14p15

private theorem cover14p16 : Certified face14.2 face14.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover14p18 : Certified face14.2 face14.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover14p20 : Certified face14.2 face14.1 (-7) (-3) 64 :=
  ⟨(.split (.split (.box (-31) (-15) 256) (.box (-31) (-13) 256) (.box (-29) (-15) 256) (.box (-29) (-13) 256)) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover14p21 : Certified face14.2 face14.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.split (.box (-51) (-15) 512) (.box (-51) (-13) 512) (.box (-49) (-15) 512) (.box (-49) (-13) 512)) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover14p22 : Certified face14.2 face14.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover14p24 : Certified face14.2 face14.1 (-11) (-3) 128 :=
  ⟨(.split (.split (.box (-47) (-15) 512) (.box (-47) (-13) 512) (.box (-45) (-15) 512) (.box (-45) (-13) 512)) (.box (-23) (-5) 256) (.split (.box (-43) (-15) 512) (.box (-43) (-13) 512) (.box (-41) (-15) 512) (.box (-41) (-13) 512)) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover14p25 : Certified face14.2 face14.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover14p26 : Certified face14.2 face14.1 (-9) (-3) 128 :=
  ⟨(.split (.split (.box (-39) (-15) 512) (.box (-39) (-13) 512) (.box (-37) (-15) 512) (.box (-37) (-13) 512)) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.split (.box (-35) (-15) 512) (.box (-35) (-13) 512) (.box (-33) (-15) 512) (.box (-33) (-13) 512)) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.split (.box (-67) (-19) 1024) (.box (-67) (-17) 1024) (.box (-65) (-19) 1024) (.box (-65) (-17) 1024)))),by decide +kernel⟩

private theorem cover14p27 : Certified face14.2 face14.1 (-9) (-1) 128 :=
  ⟨(.split (.split (.box (-39) (-7) 512) (.box (-39) (-5) 512) (.box (-37) (-7) 512) (.box (-37) (-5) 512)) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem cover14d23 : Certified face14.2 face14.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover14p24 cover14p25 cover14p26 cover14p27

private theorem cover14d19 : Certified face14.2 face14.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover14p20 cover14p21 cover14p22 cover14d23

private theorem cover14p28 : Certified face14.2 face14.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover14p30 : Certified face14.2 face14.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover14p32 : Certified face14.2 face14.1 (-7) (-3) 128 :=
  ⟨(.split (.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)) (.split (.box (-31) (-11) 512) (.split (.box (-63) (-19) 1024) (.box (-63) (-17) 1024) (.box (-61) (-19) 1024) (.box (-61) (-17) 1024)) (.box (-29) (-11) 512) (.split (.box (-59) (-19) 1024) (.box (-59) (-17) 1024) (.box (-57) (-19) 1024) (.box (-57) (-17) 1024))) (.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)) (.split (.box (-27) (-11) 512) (.split (.box (-55) (-19) 1024) (.box (-55) (-17) 1024) (.box (-53) (-19) 1024) (.box (-53) (-17) 1024)) (.box (-25) (-11) 512) (.split (.box (-51) (-19) 1024) (.box (-51) (-17) 1024) (.box (-49) (-19) 1024) (.box (-49) (-17) 1024)))),by decide +kernel⟩

private theorem cover14p33 : Certified face14.2 face14.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.box (-15) (-1) 256) (.split (.split (.box (-55) (-15) 1024) (.box (-55) (-13) 1024) (.box (-53) (-15) 1024) (.box (-53) (-13) 1024)) (.box (-27) (-5) 512) (.split (.box (-51) (-15) 1024) (.box (-51) (-13) 1024) (.box (-49) (-15) 1024) (.box (-49) (-13) 1024)) (.split (.box (-51) (-11) 1024) (.box (-51) (-9) 1024) (.box (-49) (-11) 1024) (.box (-49) (-9) 1024))) (.split (.box (-27) (-3) 512) (.box (-27) (-1) 512) (.box (-25) (-3) 512) (.box (-25) (-1) 512))),by decide +kernel⟩

private theorem cover14p34 : Certified face14.2 face14.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.box (-23) (-9) 512) (.box (-21) (-11) 512) (.box (-21) (-9) 512)) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover14p37 : Certified face14.2 face14.1 (-23) (-7) 512 :=
  ⟨(.split (.box (-47) (-15) 1024) (.split (.box (-95) (-27) 2048) (.box (-95) (-25) 2048) (.box (-93) (-27) 2048) (.box (-93) (-25) 2048)) (.box (-45) (-15) 1024) (.split (.box (-91) (-27) 2048) (.box (-91) (-25) 2048) (.box (-89) (-27) 2048) (.box (-89) (-25) 2048))),by decide +kernel⟩

private theorem cover14p38 : Certified face14.2 face14.1 (-23) (-5) 512 :=
  ⟨(.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.split (.box (-91) (-23) 2048) (.box (-91) (-21) 2048) (.box (-89) (-23) 2048) (.box (-89) (-21) 2048)) (.box (-45) (-9) 1024)),by decide +kernel⟩

private theorem cover14p39 : Certified face14.2 face14.1 (-21) (-7) 512 :=
  ⟨(.split (.box (-43) (-15) 1024) (.split (.box (-87) (-27) 2048) (.box (-87) (-25) 2048) (.box (-85) (-27) 2048) (.box (-85) (-25) 2048)) (.box (-41) (-15) 1024) (.split (.box (-83) (-27) 2048) (.box (-83) (-25) 2048) (.box (-81) (-27) 2048) (.box (-81) (-25) 2048))),by decide +kernel⟩

private theorem cover14p40 : Certified face14.2 face14.1 (-21) (-5) 512 :=
  ⟨(.split (.split (.box (-87) (-23) 2048) (.box (-87) (-21) 2048) (.box (-85) (-23) 2048) (.box (-85) (-21) 2048)) (.box (-43) (-9) 1024) (.split (.box (-83) (-23) 2048) (.box (-83) (-21) 2048) (.box (-81) (-23) 2048) (.box (-81) (-21) 2048)) (.box (-41) (-9) 1024)),by decide +kernel⟩

private theorem cover14d36 : Certified face14.2 face14.1 (-11) (-3) 256 :=
  merge (-11) (-3) 256 cover14p37 cover14p38 cover14p39 cover14p40

private theorem cover14p41 : Certified face14.2 face14.1 (-11) (-1) 256 :=
  ⟨(.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)),by decide +kernel⟩

private theorem cover14p43 : Certified face14.2 face14.1 (-19) (-7) 512 :=
  ⟨(.split (.box (-39) (-15) 1024) (.split (.box (-79) (-27) 2048) (.box (-79) (-25) 2048) (.box (-77) (-27) 2048) (.box (-77) (-25) 2048)) (.box (-37) (-15) 1024) (.split (.box (-75) (-27) 2048) (.box (-75) (-25) 2048) (.box (-73) (-27) 2048) (.box (-73) (-25) 2048))),by decide +kernel⟩

private theorem cover14p44 : Certified face14.2 face14.1 (-19) (-5) 512 :=
  ⟨(.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.split (.box (-75) (-23) 2048) (.box (-75) (-21) 2048) (.box (-73) (-23) 2048) (.box (-73) (-21) 2048)) (.split (.box (-75) (-19) 2048) (.box (-75) (-17) 2048) (.box (-73) (-19) 2048) (.box (-73) (-17) 2048))),by decide +kernel⟩

private theorem cover14p45 : Certified face14.2 face14.1 (-17) (-7) 512 :=
  ⟨(.split (.box (-35) (-15) 1024) (.box (-35) (-13) 1024) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)),by decide +kernel⟩

private theorem cover14p46 : Certified face14.2 face14.1 (-17) (-5) 512 :=
  ⟨(.split (.split (.box (-71) (-23) 2048) (.box (-71) (-21) 2048) (.box (-69) (-23) 2048) (.box (-69) (-21) 2048)) (.split (.box (-71) (-19) 2048) (.box (-71) (-17) 2048) (.box (-69) (-19) 2048) (.box (-69) (-17) 2048)) (.split (.box (-67) (-23) 2048) (.box (-67) (-21) 2048) (.box (-65) (-23) 2048) (.box (-65) (-21) 2048)) (.split (.box (-67) (-19) 2048) (.box (-67) (-17) 2048) (.box (-65) (-19) 2048) (.box (-65) (-17) 2048))),by decide +kernel⟩

private theorem cover14d42 : Certified face14.2 face14.1 (-9) (-3) 256 :=
  merge (-9) (-3) 256 cover14p43 cover14p44 cover14p45 cover14p46

private theorem cover14p47 : Certified face14.2 face14.1 (-9) (-1) 256 :=
  ⟨(.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover14d35 : Certified face14.2 face14.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover14d36 cover14p41 cover14d42 cover14p47

private theorem cover14d31 : Certified face14.2 face14.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover14p32 cover14p33 cover14p34 cover14d35

private theorem cover14p48 : Certified face14.2 face14.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover14p50 : Certified face14.2 face14.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover14p53 : Certified face14.2 face14.1 (-15) (-7) 512 :=
  ⟨(.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)),by decide +kernel⟩

private theorem cover14p54 : Certified face14.2 face14.1 (-15) (-5) 512 :=
  ⟨(.split (.split (.box (-63) (-23) 2048) (.box (-63) (-21) 2048) (.box (-61) (-23) 2048) (.box (-61) (-21) 2048)) (.split (.box (-63) (-19) 2048) (.box (-63) (-17) 2048) (.box (-61) (-19) 2048) (.box (-61) (-17) 2048)) (.split (.box (-59) (-23) 2048) (.box (-59) (-21) 2048) (.box (-57) (-23) 2048) (.box (-57) (-21) 2048)) (.split (.box (-59) (-19) 2048) (.box (-59) (-17) 2048) (.box (-57) (-19) 2048) (.box (-57) (-17) 2048))),by decide +kernel⟩

private theorem cover14p55 : Certified face14.2 face14.1 (-13) (-7) 512 :=
  ⟨(.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)),by decide +kernel⟩

private theorem cover14p57 : Certified face14.2 face14.1 (-27) (-11) 1024 :=
  ⟨(.split (.box (-55) (-23) 2048) (.box (-55) (-21) 2048) (.box (-53) (-23) 2048) (.box (-53) (-21) 2048)),by decide +kernel⟩

private theorem cover14p58 : Certified face14.2 face14.1 (-27) (-9) 1024 :=
  ⟨(.split (.box (-55) (-19) 2048) (.box (-55) (-17) 2048) (.split (.box (-107) (-39) 4096) (.box (-107) (-37) 4096) (.box (-105) (-39) 4096) (.box (-105) (-37) 4096)) (.split (.box (-107) (-35) 4096) (.box (-107) (-33) 4096) (.box (-105) (-35) 4096) (.box (-105) (-33) 4096))),by decide +kernel⟩

private theorem cover14p59 : Certified face14.2 face14.1 (-25) (-11) 1024 :=
  ⟨(.split (.box (-51) (-23) 2048) (.box (-51) (-21) 2048) (.box (-49) (-23) 2048) (.box (-49) (-21) 2048)),by decide +kernel⟩

private theorem cover14p60 : Certified face14.2 face14.1 (-25) (-9) 1024 :=
  ⟨(.split (.split (.box (-103) (-39) 4096) (.box (-103) (-37) 4096) (.box (-101) (-39) 4096) (.box (-101) (-37) 4096)) (.split (.box (-103) (-35) 4096) (.box (-103) (-33) 4096) (.box (-101) (-35) 4096) (.box (-101) (-33) 4096)) (.split (.box (-99) (-39) 4096) (.box (-99) (-37) 4096) (.box (-97) (-39) 4096) (.box (-97) (-37) 4096)) (.split (.box (-99) (-35) 4096) (.box (-99) (-33) 4096) (.box (-97) (-35) 4096) (.box (-97) (-33) 4096))),by decide +kernel⟩

private theorem cover14d56 : Certified face14.2 face14.1 (-13) (-5) 512 :=
  merge (-13) (-5) 512 cover14p57 cover14p58 cover14p59 cover14p60

private theorem cover14d52 : Certified face14.2 face14.1 (-7) (-3) 256 :=
  merge (-7) (-3) 256 cover14p53 cover14p54 cover14p55 cover14d56

private theorem cover14p61 : Certified face14.2 face14.1 (-7) (-1) 256 :=
  ⟨(.split (.split (.box (-31) (-7) 1024) (.box (-31) (-5) 1024) (.box (-29) (-7) 1024) (.box (-29) (-5) 1024)) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.split (.box (-51) (-15) 2048) (.box (-51) (-13) 2048) (.box (-49) (-15) 2048) (.box (-49) (-13) 2048)) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover14p63 : Certified face14.2 face14.1 (-11) (-7) 512 :=
  ⟨(.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)),by decide +kernel⟩

private theorem cover14p65 : Certified face14.2 face14.1 (-23) (-11) 1024 :=
  ⟨(.split (.box (-47) (-23) 2048) (.box (-47) (-21) 2048) (.box (-45) (-23) 2048) (.box (-45) (-21) 2048)),by decide +kernel⟩

private theorem cover14p66 : Certified face14.2 face14.1 (-23) (-9) 1024 :=
  ⟨(.split (.split (.box (-95) (-39) 4096) (.box (-95) (-37) 4096) (.box (-93) (-39) 4096) (.box (-93) (-37) 4096)) (.split (.box (-95) (-35) 4096) (.box (-95) (-33) 4096) (.box (-93) (-35) 4096) (.box (-93) (-33) 4096)) (.split (.box (-91) (-39) 4096) (.box (-91) (-37) 4096) (.box (-89) (-39) 4096) (.box (-89) (-37) 4096)) (.split (.box (-91) (-35) 4096) (.box (-91) (-33) 4096) (.split (.box (-179) (-71) 8192) (.box (-179) (-69) 8192) (.box (-177) (-71) 8192) (.box (-177) (-69) 8192)) (.box (-89) (-33) 4096))),by decide +kernel⟩

private theorem cover14p67 : Certified face14.2 face14.1 (-21) (-11) 1024 :=
  ⟨(.split (.box (-43) (-23) 2048) (.box (-43) (-21) 2048) (.box (-41) (-23) 2048) (.box (-41) (-21) 2048)),by decide +kernel⟩

private theorem cover14p69 : Certified face14.2 face14.1 (-43) (-19) 2048 :=
  ⟨(.split (.box (-87) (-39) 4096) (.box (-87) (-37) 4096) (.box (-85) (-39) 4096) (.box (-85) (-37) 4096)),by decide +kernel⟩

private theorem cover14p70 : Certified face14.2 face14.1 (-43) (-17) 2048 :=
  ⟨(.split (.split (.box (-175) (-71) 8192) (.box (-175) (-69) 8192) (.box (-173) (-71) 8192) (.box (-173) (-69) 8192)) (.split (.box (-175) (-67) 8192) (.box (-175) (-65) 8192) (.box (-173) (-67) 8192) (.box (-173) (-65) 8192)) (.split (.box (-171) (-71) 8192) (.box (-171) (-69) 8192) (.box (-169) (-71) 8192) (.box (-169) (-69) 8192)) (.split (.box (-171) (-67) 8192) (.box (-171) (-65) 8192) (.box (-169) (-67) 8192) (.box (-169) (-65) 8192))),by decide +kernel⟩

private theorem cover14p71 : Certified face14.2 face14.1 (-41) (-19) 2048 :=
  ⟨(.box (-41) (-19) 2048),by decide +kernel⟩

private theorem cover14p72 : Certified face14.2 face14.1 (-41) (-17) 2048 :=
  ⟨(.split (.split (.box (-167) (-71) 8192) (.box (-167) (-69) 8192) (.box (-165) (-71) 8192) (.box (-165) (-69) 8192)) (.split (.box (-167) (-67) 8192) (.box (-167) (-65) 8192) (.box (-165) (-67) 8192) (.box (-165) (-65) 8192)) (.box (-81) (-35) 4096) (.split (.box (-163) (-67) 8192) (.box (-163) (-65) 8192) (.box (-161) (-67) 8192) (.box (-161) (-65) 8192))),by decide +kernel⟩

private theorem cover14d68 : Certified face14.2 face14.1 (-21) (-9) 1024 :=
  merge (-21) (-9) 1024 cover14p69 cover14p70 cover14p71 cover14p72

private theorem cover14d64 : Certified face14.2 face14.1 (-11) (-5) 512 :=
  merge (-11) (-5) 512 cover14p65 cover14p66 cover14p67 cover14d68

private theorem cover14p73 : Certified face14.2 face14.1 (-9) (-7) 512 :=
  ⟨(.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)),by decide +kernel⟩

private theorem cover14p75 : Certified face14.2 face14.1 (-19) (-11) 1024 :=
  ⟨(.box (-19) (-11) 1024),by decide +kernel⟩

private theorem cover14p77 : Certified face14.2 face14.1 (-39) (-19) 2048 :=
  ⟨(.box (-39) (-19) 2048),by decide +kernel⟩

private theorem cover14p79 : Certified face14.2 face14.1 (-79) (-35) 4096 :=
  ⟨(.box (-79) (-35) 4096),by decide +kernel⟩

private theorem cover14p80 : Certified face14.2 face14.1 (-79) (-33) 4096 :=
  ⟨(.split (.box (-159) (-67) 8192) (.split (.box (-319) (-131) 16384) (.box (-319) (-129) 16384) (.box (-317) (-131) 16384) (.box (-317) (-129) 16384)) (.box (-157) (-67) 8192) (.split (.box (-315) (-131) 16384) (.box (-315) (-129) 16384) (.box (-313) (-131) 16384) (.split (.box (-627) (-259) 32768) (.box (-627) (-257) 32768) (.box (-625) (-259) 32768) (.box (-625) (-257) 32768)))),by decide +kernel⟩

private theorem cover14p81 : Certified face14.2 face14.1 (-77) (-35) 4096 :=
  ⟨(.box (-77) (-35) 4096),by decide +kernel⟩

private theorem cover14p83 : Certified face14.2 face14.1 (-155) (-67) 8192 :=
  ⟨(.box (-155) (-67) 8192),by decide +kernel⟩

private theorem cover14p84 : Certified face14.2 face14.1 (-155) (-65) 8192 :=
  ⟨(.split (.box (-311) (-131) 16384) (.split (.box (-623) (-259) 32768) (.split (.box (-1247) (-515) 65536) (.box (-1247) (-513) 65536) (.box (-1245) (-515) 65536) (.box (-1245) (-513) 65536)) (.box (-621) (-259) 32768) (.split (.box (-1243) (-515) 65536) (.box (-1243) (-513) 65536) (.box (-1241) (-515) 65536) (.box (-1241) (-513) 65536))) (.box (-309) (-131) 16384) (.split (.box (-619) (-259) 32768) (.split (.box (-1239) (-515) 65536) (.box (-1239) (-513) 65536) (.box (-1237) (-515) 65536) (.box (-1237) (-513) 65536)) (.box (-617) (-259) 32768) (.split (.box (-1235) (-515) 65536) (.box (-1235) (-513) 65536) (.box (-1233) (-515) 65536) (.box (-1233) (-513) 65536)))),by decide +kernel⟩

private theorem cover14p85 : Certified face14.2 face14.1 (-153) (-67) 8192 :=
  ⟨(.box (-153) (-67) 8192),by decide +kernel⟩

private theorem cover14p86 : Certified face14.2 face14.1 (-153) (-65) 8192 :=
  ⟨(.split (.box (-307) (-131) 16384) (.split (.box (-615) (-259) 32768) (.split (.box (-1231) (-515) 65536) (.box (-1231) (-513) 65536) (.box (-1229) (-515) 65536) (.box (-1229) (-513) 65536)) (.box (-613) (-259) 32768) (.box (-613) (-257) 32768)) (.box (-305) (-131) 16384) (.split (.box (-611) (-259) 32768) (.box (-611) (-257) 32768) (.box (-609) (-259) 32768) (.box (-609) (-257) 32768))),by decide +kernel⟩

private theorem cover14d82 : Certified face14.2 face14.1 (-77) (-33) 4096 :=
  merge (-77) (-33) 4096 cover14p83 cover14p84 cover14p85 cover14p86

private theorem cover14d78 : Certified face14.2 face14.1 (-39) (-17) 2048 :=
  merge (-39) (-17) 2048 cover14p79 cover14p80 cover14p81 cover14d82

private theorem cover14p87 : Certified face14.2 face14.1 (-37) (-19) 2048 :=
  ⟨(.box (-37) (-19) 2048),by decide +kernel⟩

private theorem cover14p88 : Certified face14.2 face14.1 (-37) (-17) 2048 :=
  ⟨(.split (.box (-75) (-35) 4096) (.split (.box (-151) (-67) 8192) (.split (.box (-303) (-131) 16384) (.box (-303) (-129) 16384) (.box (-301) (-131) 16384) (.box (-301) (-129) 16384)) (.box (-149) (-67) 8192) (.box (-149) (-65) 8192)) (.box (-73) (-35) 4096) (.split (.box (-147) (-67) 8192) (.box (-147) (-65) 8192) (.box (-145) (-67) 8192) (.box (-145) (-65) 8192))),by decide +kernel⟩

private theorem cover14d76 : Certified face14.2 face14.1 (-19) (-9) 1024 :=
  merge (-19) (-9) 1024 cover14p77 cover14d78 cover14p87 cover14p88

private theorem cover14p89 : Certified face14.2 face14.1 (-17) (-11) 1024 :=
  ⟨(.box (-17) (-11) 1024),by decide +kernel⟩

private theorem cover14p90 : Certified face14.2 face14.1 (-17) (-9) 1024 :=
  ⟨(.split (.box (-35) (-19) 2048) (.split (.box (-71) (-35) 4096) (.box (-71) (-33) 4096) (.box (-69) (-35) 4096) (.box (-69) (-33) 4096)) (.box (-33) (-19) 2048) (.split (.box (-67) (-35) 4096) (.box (-67) (-33) 4096) (.box (-65) (-35) 4096) (.box (-65) (-33) 4096))),by decide +kernel⟩

private theorem cover14d74 : Certified face14.2 face14.1 (-9) (-5) 512 :=
  merge (-9) (-5) 512 cover14p75 cover14d76 cover14p89 cover14p90

private theorem cover14d62 : Certified face14.2 face14.1 (-5) (-3) 256 :=
  merge (-5) (-3) 256 cover14p63 cover14d64 cover14p73 cover14d74

private theorem cover14p92 : Certified face14.2 face14.1 (-11) (-3) 512 :=
  ⟨(.split (.split (.box (-47) (-15) 2048) (.box (-47) (-13) 2048) (.box (-45) (-15) 2048) (.box (-45) (-13) 2048)) (.box (-23) (-5) 1024) (.split (.split (.box (-87) (-31) 4096) (.box (-87) (-29) 4096) (.box (-85) (-31) 4096) (.box (-85) (-29) 4096)) (.box (-43) (-13) 2048) (.split (.split (.box (-167) (-63) 8192) (.box (-167) (-61) 8192) (.box (-165) (-63) 8192) (.box (-165) (-61) 8192)) (.box (-83) (-29) 4096) (.split (.box (-163) (-63) 8192) (.box (-163) (-61) 8192) (.box (-161) (-63) 8192) (.box (-161) (-61) 8192)) (.box (-81) (-29) 4096)) (.box (-41) (-13) 2048)) (.box (-21) (-5) 1024)),by decide +kernel⟩

private theorem cover14p93 : Certified face14.2 face14.1 (-11) (-1) 512 :=
  ⟨(.box (-11) (-1) 512),by decide +kernel⟩

private theorem cover14p97 : Certified face14.2 face14.1 (-79) (-31) 4096 :=
  ⟨(.split (.split (.box (-319) (-127) 16384) (.box (-319) (-125) 16384) (.box (-317) (-127) 16384) (.box (-317) (-125) 16384)) (.box (-159) (-61) 8192) (.split (.box (-315) (-127) 16384) (.box (-315) (-125) 16384) (.split (.box (-627) (-255) 32768) (.box (-627) (-253) 32768) (.box (-625) (-255) 32768) (.box (-625) (-253) 32768)) (.box (-313) (-125) 16384)) (.box (-157) (-61) 8192)),by decide +kernel⟩

private theorem cover14p98 : Certified face14.2 face14.1 (-79) (-29) 4096 :=
  ⟨(.box (-79) (-29) 4096),by decide +kernel⟩

private theorem cover14p101 : Certified face14.2 face14.1 (-311) (-127) 16384 :=
  ⟨(.split (.split (.box (-1247) (-511) 65536) (.box (-1247) (-509) 65536) (.box (-1245) (-511) 65536) (.box (-1245) (-509) 65536)) (.box (-623) (-253) 32768) (.split (.box (-1243) (-511) 65536) (.box (-1243) (-509) 65536) (.box (-1241) (-511) 65536) (.box (-1241) (-509) 65536)) (.box (-621) (-253) 32768)),by decide +kernel⟩

private theorem cover14p102 : Certified face14.2 face14.1 (-311) (-125) 16384 :=
  ⟨(.box (-311) (-125) 16384),by decide +kernel⟩

private theorem cover14p103 : Certified face14.2 face14.1 (-309) (-127) 16384 :=
  ⟨(.split (.split (.box (-1239) (-511) 65536) (.box (-1239) (-509) 65536) (.box (-1237) (-511) 65536) (.box (-1237) (-509) 65536)) (.box (-619) (-253) 32768) (.split (.split (.box (-2471) (-1023) 131072) (.box (-2471) (-1021) 131072) (.box (-2469) (-1023) 131072) (.box (-2469) (-1021) 131072)) (.split (.box (-2471) (-1019) 131072) (.box (-2471) (-1017) 131072) (.box (-2469) (-1019) 131072) (.box (-2469) (-1017) 131072)) (.split (.box (-2467) (-1023) 131072) (.box (-2467) (-1021) 131072) (.box (-2465) (-1023) 131072) (.box (-2465) (-1021) 131072)) (.split (.box (-2467) (-1019) 131072) (.box (-2467) (-1017) 131072) (.box (-2465) (-1019) 131072) (.box (-2465) (-1017) 131072))) (.box (-617) (-253) 32768)),by decide +kernel⟩

private theorem cover14p104 : Certified face14.2 face14.1 (-309) (-125) 16384 :=
  ⟨(.box (-309) (-125) 16384),by decide +kernel⟩

private theorem cover14d100 : Certified face14.2 face14.1 (-155) (-63) 8192 :=
  merge (-155) (-63) 8192 cover14p101 cover14p102 cover14p103 cover14p104

private theorem cover14p105 : Certified face14.2 face14.1 (-155) (-61) 8192 :=
  ⟨(.box (-155) (-61) 8192),by decide +kernel⟩

private theorem cover14p108 : Certified face14.2 face14.1 (-615) (-255) 32768 :=
  ⟨(.split (.split (.box (-2463) (-1023) 131072) (.box (-2463) (-1021) 131072) (.box (-2461) (-1023) 131072) (.box (-2461) (-1021) 131072)) (.split (.box (-2463) (-1019) 131072) (.box (-2463) (-1017) 131072) (.box (-2461) (-1019) 131072) (.box (-2461) (-1017) 131072)) (.split (.box (-2459) (-1023) 131072) (.box (-2459) (-1021) 131072) (.box (-2457) (-1023) 131072) (.box (-2457) (-1021) 131072)) (.split (.box (-2459) (-1019) 131072) (.box (-2459) (-1017) 131072) (.box (-2457) (-1019) 131072) (.box (-2457) (-1017) 131072))),by decide +kernel⟩

private theorem cover14p109 : Certified face14.2 face14.1 (-615) (-253) 32768 :=
  ⟨(.split (.box (-1231) (-507) 65536) (.box (-1231) (-505) 65536) (.box (-1229) (-507) 65536) (.box (-1229) (-505) 65536)),by decide +kernel⟩

private theorem cover14p110 : Certified face14.2 face14.1 (-613) (-255) 32768 :=
  ⟨(.split (.split (.box (-2455) (-1023) 131072) (.box (-2455) (-1021) 131072) (.box (-2453) (-1023) 131072) (.box (-2453) (-1021) 131072)) (.split (.box (-2455) (-1019) 131072) (.box (-2455) (-1017) 131072) (.box (-2453) (-1019) 131072) (.box (-2453) (-1017) 131072)) (.box (-1225) (-511) 65536) (.split (.box (-2451) (-1019) 131072) (.box (-2451) (-1017) 131072) (.box (-2449) (-1019) 131072) (.box (-2449) (-1017) 131072))),by decide +kernel⟩

private theorem cover14p111 : Certified face14.2 face14.1 (-613) (-253) 32768 :=
  ⟨(.split (.box (-1227) (-507) 65536) (.box (-1227) (-505) 65536) (.split (.box (-2451) (-1015) 131072) (.box (-2451) (-1013) 131072) (.box (-2449) (-1015) 131072) (.box (-2449) (-1013) 131072)) (.box (-1225) (-505) 65536)),by decide +kernel⟩

private theorem cover14d107 : Certified face14.2 face14.1 (-307) (-127) 16384 :=
  merge (-307) (-127) 16384 cover14p108 cover14p109 cover14p110 cover14p111

private theorem cover14p112 : Certified face14.2 face14.1 (-307) (-125) 16384 :=
  ⟨(.box (-307) (-125) 16384),by decide +kernel⟩

private theorem cover14p113 : Certified face14.2 face14.1 (-305) (-127) 16384 :=
  ⟨(.split (.split (.box (-1223) (-511) 65536) (.split (.box (-2447) (-1019) 131072) (.box (-2447) (-1017) 131072) (.box (-2445) (-1019) 131072) (.box (-2445) (-1017) 131072)) (.box (-1221) (-511) 65536) (.split (.box (-2443) (-1019) 131072) (.box (-2443) (-1017) 131072) (.box (-2441) (-1019) 131072) (.box (-2441) (-1017) 131072))) (.split (.split (.box (-2447) (-1015) 131072) (.box (-2447) (-1013) 131072) (.box (-2445) (-1015) 131072) (.box (-2445) (-1013) 131072)) (.box (-1223) (-505) 65536) (.split (.box (-2443) (-1015) 131072) (.box (-2443) (-1013) 131072) (.box (-2441) (-1015) 131072) (.box (-2441) (-1013) 131072)) (.box (-1221) (-505) 65536)) (.split (.box (-1219) (-511) 65536) (.box (-1219) (-509) 65536) (.box (-1217) (-511) 65536) (.box (-1217) (-509) 65536)) (.split (.box (-1219) (-507) 65536) (.box (-1219) (-505) 65536) (.box (-1217) (-507) 65536) (.box (-1217) (-505) 65536))),by decide +kernel⟩

private theorem cover14p114 : Certified face14.2 face14.1 (-305) (-125) 16384 :=
  ⟨(.split (.box (-611) (-251) 32768) (.box (-611) (-249) 32768) (.box (-609) (-251) 32768) (.box (-609) (-249) 32768)),by decide +kernel⟩

private theorem cover14d106 : Certified face14.2 face14.1 (-153) (-63) 8192 :=
  merge (-153) (-63) 8192 cover14d107 cover14p112 cover14p113 cover14p114

private theorem cover14p115 : Certified face14.2 face14.1 (-153) (-61) 8192 :=
  ⟨(.box (-153) (-61) 8192),by decide +kernel⟩

private theorem cover14d99 : Certified face14.2 face14.1 (-77) (-31) 4096 :=
  merge (-77) (-31) 4096 cover14d100 cover14p105 cover14d106 cover14p115

private theorem cover14p116 : Certified face14.2 face14.1 (-77) (-29) 4096 :=
  ⟨(.box (-77) (-29) 4096),by decide +kernel⟩

private theorem cover14d96 : Certified face14.2 face14.1 (-39) (-15) 2048 :=
  merge (-39) (-15) 2048 cover14p97 cover14p98 cover14d99 cover14p116

private theorem cover14p117 : Certified face14.2 face14.1 (-39) (-13) 2048 :=
  ⟨(.box (-39) (-13) 2048),by decide +kernel⟩

private theorem cover14p120 : Certified face14.2 face14.1 (-151) (-63) 8192 :=
  ⟨(.split (.split (.split (.box (-1215) (-511) 65536) (.box (-1215) (-509) 65536) (.box (-1213) (-511) 65536) (.box (-1213) (-509) 65536)) (.split (.box (-1215) (-507) 65536) (.box (-1215) (-505) 65536) (.box (-1213) (-507) 65536) (.box (-1213) (-505) 65536)) (.box (-605) (-255) 32768) (.box (-605) (-253) 32768)) (.split (.box (-607) (-251) 32768) (.box (-607) (-249) 32768) (.box (-605) (-251) 32768) (.box (-605) (-249) 32768)) (.split (.box (-603) (-255) 32768) (.box (-603) (-253) 32768) (.box (-601) (-255) 32768) (.box (-601) (-253) 32768)) (.split (.box (-603) (-251) 32768) (.box (-603) (-249) 32768) (.box (-601) (-251) 32768) (.box (-601) (-249) 32768))),by decide +kernel⟩

private theorem cover14p121 : Certified face14.2 face14.1 (-151) (-61) 8192 :=
  ⟨(.split (.box (-303) (-123) 16384) (.box (-303) (-121) 16384) (.box (-301) (-123) 16384) (.box (-301) (-121) 16384)),by decide +kernel⟩

private theorem cover14p122 : Certified face14.2 face14.1 (-149) (-63) 8192 :=
  ⟨(.split (.split (.box (-599) (-255) 32768) (.box (-599) (-253) 32768) (.box (-597) (-255) 32768) (.box (-597) (-253) 32768)) (.split (.box (-599) (-251) 32768) (.box (-599) (-249) 32768) (.box (-597) (-251) 32768) (.box (-597) (-249) 32768)) (.box (-297) (-127) 16384) (.box (-297) (-125) 16384)),by decide +kernel⟩

private theorem cover14p123 : Certified face14.2 face14.1 (-149) (-61) 8192 :=
  ⟨(.split (.box (-299) (-123) 16384) (.box (-299) (-121) 16384) (.box (-297) (-123) 16384) (.box (-297) (-121) 16384)),by decide +kernel⟩

private theorem cover14d119 : Certified face14.2 face14.1 (-75) (-31) 4096 :=
  merge (-75) (-31) 4096 cover14p120 cover14p121 cover14p122 cover14p123

private theorem cover14p124 : Certified face14.2 face14.1 (-75) (-29) 4096 :=
  ⟨(.box (-75) (-29) 4096),by decide +kernel⟩

private theorem cover14p125 : Certified face14.2 face14.1 (-73) (-31) 4096 :=
  ⟨(.split (.split (.box (-295) (-127) 16384) (.box (-295) (-125) 16384) (.box (-293) (-127) 16384) (.box (-293) (-125) 16384)) (.split (.box (-295) (-123) 16384) (.box (-295) (-121) 16384) (.box (-293) (-123) 16384) (.box (-293) (-121) 16384)) (.split (.box (-291) (-127) 16384) (.box (-291) (-125) 16384) (.box (-289) (-127) 16384) (.box (-289) (-125) 16384)) (.split (.box (-291) (-123) 16384) (.box (-291) (-121) 16384) (.box (-289) (-123) 16384) (.box (-289) (-121) 16384))),by decide +kernel⟩

private theorem cover14p126 : Certified face14.2 face14.1 (-73) (-29) 4096 :=
  ⟨(.split (.box (-147) (-59) 8192) (.box (-147) (-57) 8192) (.box (-145) (-59) 8192) (.box (-145) (-57) 8192)),by decide +kernel⟩

private theorem cover14d118 : Certified face14.2 face14.1 (-37) (-15) 2048 :=
  merge (-37) (-15) 2048 cover14d119 cover14p124 cover14p125 cover14p126

private theorem cover14p127 : Certified face14.2 face14.1 (-37) (-13) 2048 :=
  ⟨(.box (-37) (-13) 2048),by decide +kernel⟩

private theorem cover14d95 : Certified face14.2 face14.1 (-19) (-7) 1024 :=
  merge (-19) (-7) 1024 cover14d96 cover14p117 cover14d118 cover14p127

private theorem cover14p128 : Certified face14.2 face14.1 (-19) (-5) 1024 :=
  ⟨(.box (-19) (-5) 1024),by decide +kernel⟩

private theorem cover14p129 : Certified face14.2 face14.1 (-17) (-7) 1024 :=
  ⟨(.split (.split (.split (.box (-143) (-63) 8192) (.box (-143) (-61) 8192) (.box (-141) (-63) 8192) (.box (-141) (-61) 8192)) (.split (.box (-143) (-59) 8192) (.box (-143) (-57) 8192) (.box (-141) (-59) 8192) (.box (-141) (-57) 8192)) (.split (.box (-139) (-63) 8192) (.box (-139) (-61) 8192) (.box (-137) (-63) 8192) (.box (-137) (-61) 8192)) (.split (.box (-139) (-59) 8192) (.box (-139) (-57) 8192) (.box (-137) (-59) 8192) (.box (-137) (-57) 8192))) (.box (-35) (-13) 2048) (.split (.box (-67) (-31) 4096) (.box (-67) (-29) 4096) (.box (-65) (-31) 4096) (.box (-65) (-29) 4096)) (.split (.box (-67) (-27) 4096) (.box (-67) (-25) 4096) (.box (-65) (-27) 4096) (.box (-65) (-25) 4096))),by decide +kernel⟩

private theorem cover14p130 : Certified face14.2 face14.1 (-17) (-5) 1024 :=
  ⟨(.box (-17) (-5) 1024),by decide +kernel⟩

private theorem cover14d94 : Certified face14.2 face14.1 (-9) (-3) 512 :=
  merge (-9) (-3) 512 cover14d95 cover14p128 cover14p129 cover14p130

private theorem cover14p131 : Certified face14.2 face14.1 (-9) (-1) 512 :=
  ⟨(.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024)),by decide +kernel⟩

private theorem cover14d91 : Certified face14.2 face14.1 (-5) (-1) 256 :=
  merge (-5) (-1) 256 cover14p92 cover14p93 cover14d94 cover14p131

private theorem cover14d51 : Certified face14.2 face14.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover14d52 cover14p61 cover14d62 cover14d91

private theorem cover14p132 : Certified face14.2 face14.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover14p134 : Certified face14.2 face14.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.split (.box (-31) (-19) 2048) (.box (-31) (-17) 2048) (.box (-29) (-19) 2048) (.box (-29) (-17) 2048)) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover14p136 : Certified face14.2 face14.1 (-7) (-3) 512 :=
  ⟨(.split (.split (.split (.box (-63) (-31) 4096) (.box (-63) (-29) 4096) (.box (-61) (-31) 4096) (.box (-61) (-29) 4096)) (.split (.box (-63) (-27) 4096) (.box (-63) (-25) 4096) (.box (-61) (-27) 4096) (.box (-61) (-25) 4096)) (.split (.box (-59) (-31) 4096) (.box (-59) (-29) 4096) (.box (-57) (-31) 4096) (.box (-57) (-29) 4096)) (.box (-29) (-13) 2048)) (.split (.box (-31) (-11) 2048) (.box (-31) (-9) 2048) (.box (-29) (-11) 2048) (.box (-29) (-9) 2048)) (.split (.box (-27) (-15) 2048) (.box (-27) (-13) 2048) (.box (-25) (-15) 2048) (.box (-25) (-13) 2048)) (.split (.box (-27) (-11) 2048) (.box (-27) (-9) 2048) (.box (-25) (-11) 2048) (.box (-25) (-9) 2048))),by decide +kernel⟩

private theorem cover14p137 : Certified face14.2 face14.1 (-7) (-1) 512 :=
  ⟨(.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)),by decide +kernel⟩

private theorem cover14p138 : Certified face14.2 face14.1 (-5) (-3) 512 :=
  ⟨(.split (.split (.box (-23) (-15) 2048) (.box (-23) (-13) 2048) (.box (-21) (-15) 2048) (.box (-21) (-13) 2048)) (.split (.box (-23) (-11) 2048) (.box (-23) (-9) 2048) (.box (-21) (-11) 2048) (.box (-21) (-9) 2048)) (.box (-9) (-7) 1024) (.split (.box (-19) (-11) 2048) (.box (-19) (-9) 2048) (.box (-17) (-11) 2048) (.box (-17) (-9) 2048))),by decide +kernel⟩

private theorem cover14p139 : Certified face14.2 face14.1 (-5) (-1) 512 :=
  ⟨(.split (.split (.box (-23) (-7) 2048) (.box (-23) (-5) 2048) (.box (-21) (-7) 2048) (.box (-21) (-5) 2048)) (.box (-11) (-1) 1024) (.split (.box (-19) (-7) 2048) (.box (-19) (-5) 2048) (.box (-17) (-7) 2048) (.box (-17) (-5) 2048)) (.split (.box (-19) (-3) 2048) (.box (-19) (-1) 2048) (.box (-17) (-3) 2048) (.box (-17) (-1) 2048))),by decide +kernel⟩

private theorem cover14d135 : Certified face14.2 face14.1 (-3) (-1) 256 :=
  merge (-3) (-1) 256 cover14p136 cover14p137 cover14p138 cover14p139

private theorem cover14p140 : Certified face14.2 face14.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover14p142 : Certified face14.2 face14.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.split (.box (-15) (-11) 2048) (.box (-15) (-9) 2048) (.box (-13) (-11) 2048) (.box (-13) (-9) 2048)) (.box (-5) (-7) 1024) (.box (-5) (-5) 1024)),by decide +kernel⟩

private theorem cover14p143 : Certified face14.2 face14.1 (-3) (-1) 512 :=
  ⟨(.split (.split (.box (-15) (-7) 2048) (.box (-15) (-5) 2048) (.box (-13) (-7) 2048) (.box (-13) (-5) 2048)) (.split (.box (-15) (-3) 2048) (.box (-15) (-1) 2048) (.box (-13) (-3) 2048) (.box (-13) (-1) 2048)) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.box (-19) (-9) 4096) (.box (-17) (-11) 4096) (.box (-17) (-9) 4096))) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.box (-9) (-3) 2048) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover14p144 : Certified face14.2 face14.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover14p146 : Certified face14.2 face14.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.box (-5) (-5) 2048)),by decide +kernel⟩

private theorem cover14p147 : Certified face14.2 face14.1 (-3) (-1) 1024 :=
  ⟨(.split (.split (.box (-15) (-7) 4096) (.box (-15) (-5) 4096) (.split (.box (-27) (-15) 8192) (.box (-27) (-13) 8192) (.box (-25) (-15) 8192) (.box (-25) (-13) 8192)) (.box (-13) (-5) 4096)) (.box (-7) (-1) 2048) (.split (.box (-11) (-7) 4096) (.split (.box (-23) (-11) 8192) (.box (-23) (-9) 8192) (.box (-21) (-11) 8192) (.box (-21) (-9) 8192)) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)) (.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.box (-9) (-3) 4096) (.box (-9) (-1) 4096))),by decide +kernel⟩

private theorem cover14p148 : Certified face14.2 face14.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover14p149 : Certified face14.2 face14.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover14d145 : Certified face14.2 face14.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover14p146 cover14p147 cover14p148 cover14p149

private theorem cover14d141 : Certified face14.2 face14.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover14p142 cover14p143 cover14p144 cover14d145

private theorem cover14d133 : Certified face14.2 face14.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover14p134 cover14d135 cover14p140 cover14d141

private theorem cover14d49 : Certified face14.2 face14.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover14p50 cover14d51 cover14p132 cover14d133

private theorem cover14d29 : Certified face14.2 face14.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover14p30 cover14d31 cover14p48 cover14d49

private theorem cover14d17 : Certified face14.2 face14.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover14p18 cover14d19 cover14p28 cover14d29

private theorem cover14d9 : Certified face14.2 face14.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover14p10 cover14d11 cover14p16 cover14d17

private theorem cover14d5 : Certified face14.2 face14.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover14p6 cover14p7 cover14p8 cover14d9

private theorem cover14d1 : Certified face14.2 face14.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover14p2 cover14p3 cover14p4 cover14d5

private theorem cover14p151 : Certified face14.2 face14.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover14p152 : Certified face14.2 face14.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover14p154 : Certified face14.2 face14.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.box (-9) 1 32) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover14p155 : Certified face14.2 face14.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover14p157 : Certified face14.2 face14.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover14p158 : Certified face14.2 face14.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover14p160 : Certified face14.2 face14.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.box (-11) 1 128) (.box (-11) 3 128) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover14p161 : Certified face14.2 face14.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover14p163 : Certified face14.2 face14.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)) (.split (.box (-11) 1 256) (.box (-11) 3 256) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.box (-17) 3 512)) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))) (.split (.box (-11) 5 256) (.box (-11) 7 256) (.box (-9) 5 256) (.box (-9) 7 256))),by decide +kernel⟩

private theorem cover14p164 : Certified face14.2 face14.1 (-3) 3 64 :=
  ⟨(.box (-3) 3 64),by decide +kernel⟩

private theorem cover14p166 : Certified face14.2 face14.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.split (.box (-15) 5 512) (.box (-15) 7 512) (.box (-13) 5 512) (.box (-13) 7 512)) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512))),by decide +kernel⟩

private theorem cover14p167 : Certified face14.2 face14.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.box (-7) 7 256) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover14p169 : Certified face14.2 face14.1 (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover14p170 : Certified face14.2 face14.1 (-3) 3 256 :=
  ⟨(.split (.split (.box (-15) 9 1024) (.box (-15) 11 1024) (.box (-13) 9 1024) (.box (-13) 11 1024)) (.split (.box (-15) 13 1024) (.box (-15) 15 1024) (.box (-13) 13 1024) (.box (-13) 15 1024)) (.split (.box (-11) 9 1024) (.box (-11) 11 1024) (.box (-9) 9 1024) (.box (-9) 11 1024)) (.split (.box (-11) 13 1024) (.box (-11) 15 1024) (.box (-9) 13 1024) (.box (-9) 15 1024))),by decide +kernel⟩

private theorem cover14p172 : Certified face14.2 face14.1 (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem cover14p173 : Certified face14.2 face14.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover14p175 : Certified face14.2 face14.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem cover14p176 : Certified face14.2 face14.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover14p177 : Certified face14.2 face14.1 (-1) 1 1024 :=
  ⟨(.split (.split (.box (-7) 1 4096) (.box (-7) 3 4096) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.box (-5) 5 4096) (.box (-5) 7 4096)) (.split (.box (-3) 1 4096) (.box (-3) 3 4096) (.box (-1) 1 4096) (.box (-1) 3 4096)) (.split (.box (-3) 5 4096) (.box (-3) 7 4096) (.box (-1) 5 4096) (.box (-1) 7 4096))),by decide +kernel⟩

private theorem cover14p178 : Certified face14.2 face14.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.box (-3) 7 2048) (.split (.box (-3) 9 4096) (.box (-3) 11 4096) (.box (-1) 9 4096) (.box (-1) 11 4096)) (.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.box (-1) 13 4096) (.box (-1) 15 4096))),by decide +kernel⟩

private theorem cover14d174 : Certified face14.2 face14.1 (-1) 1 512 :=
  merge (-1) 1 512 cover14p175 cover14p176 cover14p177 cover14p178

private theorem cover14p179 : Certified face14.2 face14.1 (-1) 3 512 :=
  ⟨(.split (.box (-3) 5 1024) (.box (-3) 7 1024) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover14d171 : Certified face14.2 face14.1 (-1) 1 256 :=
  merge (-1) 1 256 cover14p172 cover14p173 cover14d174 cover14p179

private theorem cover14p180 : Certified face14.2 face14.1 (-1) 3 256 :=
  ⟨(.split (.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)) (.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.box (-1) 9 1024) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover14d168 : Certified face14.2 face14.1 (-1) 1 128 :=
  merge (-1) 1 128 cover14p169 cover14p170 cover14d171 cover14p180

private theorem cover14p182 : Certified face14.2 face14.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover14p183 : Certified face14.2 face14.1 (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem cover14p184 : Certified face14.2 face14.1 (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover14p185 : Certified face14.2 face14.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.split (.box (-3) 49 2048) (.box (-3) 51 2048) (.box (-1) 49 2048) (.box (-1) 51 2048)) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover14d181 : Certified face14.2 face14.1 (-1) 3 128 :=
  merge (-1) 3 128 cover14p182 cover14p183 cover14p184 cover14p185

private theorem cover14d165 : Certified face14.2 face14.1 (-1) 1 64 :=
  merge (-1) 1 64 cover14p166 cover14p167 cover14d168 cover14d181

private theorem cover14p186 : Certified face14.2 face14.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover14d162 : Certified face14.2 face14.1 (-1) 1 32 :=
  merge (-1) 1 32 cover14p163 cover14p164 cover14d165 cover14p186

private theorem cover14p187 : Certified face14.2 face14.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover14d159 : Certified face14.2 face14.1 (-1) 1 16 :=
  merge (-1) 1 16 cover14p160 cover14p161 cover14d162 cover14p187

private theorem cover14p188 : Certified face14.2 face14.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover14d156 : Certified face14.2 face14.1 (-1) 1 8 :=
  merge (-1) 1 8 cover14p157 cover14p158 cover14d159 cover14p188

private theorem cover14p189 : Certified face14.2 face14.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover14d153 : Certified face14.2 face14.1 (-1) 1 4 :=
  merge (-1) 1 4 cover14p154 cover14p155 cover14d156 cover14p189

private theorem cover14p190 : Certified face14.2 face14.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover14d150 : Certified face14.2 face14.1 (-1) 1 2 :=
  merge (-1) 1 2 cover14p151 cover14p152 cover14d153 cover14p190

private theorem cover14p192 : Certified face14.2 face14.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover14p194 : Certified face14.2 face14.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover14p196 : Certified face14.2 face14.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover14p198 : Certified face14.2 face14.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover14p199 : Certified face14.2 face14.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover14p200 : Certified face14.2 face14.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover14p201 : Certified face14.2 face14.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover14d197 : Certified face14.2 face14.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover14p198 cover14p199 cover14p200 cover14p201

private theorem cover14p202 : Certified face14.2 face14.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover14p203 : Certified face14.2 face14.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover14d195 : Certified face14.2 face14.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover14p196 cover14d197 cover14p202 cover14p203

private theorem cover14p204 : Certified face14.2 face14.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover14p205 : Certified face14.2 face14.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover14d193 : Certified face14.2 face14.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover14p194 cover14d195 cover14p204 cover14p205

private theorem cover14p206 : Certified face14.2 face14.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover14p207 : Certified face14.2 face14.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover14d191 : Certified face14.2 face14.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover14p192 cover14d193 cover14p206 cover14p207

private theorem cover14p216 : Certified face14.2 face14.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)) (.split (.box 1 13 4096) (.box 1 15 4096) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover14p217 : Certified face14.2 face14.1 1 3 512 :=
  ⟨(.split (.split (.split (.box 1 17 4096) (.box 1 19 4096) (.box 3 17 4096) (.box 3 19 4096)) (.split (.box 1 21 4096) (.box 1 23 4096) (.box 3 21 4096) (.box 3 23 4096)) (.box 3 9 2048) (.box 3 11 2048)) (.split (.split (.box 1 25 4096) (.box 1 27 4096) (.box 3 25 4096) (.box 3 27 4096)) (.box 1 15 2048) (.split (.box 5 25 4096) (.box 5 27 4096) (.box 7 25 4096) (.box 7 27 4096)) (.split (.box 5 29 4096) (.box 5 31 4096) (.box 7 29 4096) (.box 7 31 4096))) (.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)) (.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048))),by decide +kernel⟩

private theorem cover14p218 : Certified face14.2 face14.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover14p219 : Certified face14.2 face14.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover14d215 : Certified face14.2 face14.1 1 1 256 :=
  merge 1 1 256 cover14p216 cover14p217 cover14p218 cover14p219

private theorem cover14p221 : Certified face14.2 face14.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)) (.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover14p222 : Certified face14.2 face14.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover14p223 : Certified face14.2 face14.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover14p224 : Certified face14.2 face14.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover14d220 : Certified face14.2 face14.1 1 3 256 :=
  merge 1 3 256 cover14p221 cover14p222 cover14p223 cover14p224

private theorem cover14p225 : Certified face14.2 face14.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover14p226 : Certified face14.2 face14.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover14d214 : Certified face14.2 face14.1 1 1 128 :=
  merge 1 1 128 cover14d215 cover14d220 cover14p225 cover14p226

private theorem cover14p229 : Certified face14.2 face14.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover14p230 : Certified face14.2 face14.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover14p231 : Certified face14.2 face14.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover14p232 : Certified face14.2 face14.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover14d228 : Certified face14.2 face14.1 1 5 256 :=
  merge 1 5 256 cover14p229 cover14p230 cover14p231 cover14p232

private theorem cover14p234 : Certified face14.2 face14.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover14p235 : Certified face14.2 face14.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover14p236 : Certified face14.2 face14.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover14p237 : Certified face14.2 face14.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover14d233 : Certified face14.2 face14.1 1 7 256 :=
  merge 1 7 256 cover14p234 cover14p235 cover14p236 cover14p237

private theorem cover14p238 : Certified face14.2 face14.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover14p239 : Certified face14.2 face14.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover14d227 : Certified face14.2 face14.1 1 3 128 :=
  merge 1 3 128 cover14d228 cover14d233 cover14p238 cover14p239

private theorem cover14p240 : Certified face14.2 face14.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover14p241 : Certified face14.2 face14.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover14d213 : Certified face14.2 face14.1 1 1 64 :=
  merge 1 1 64 cover14d214 cover14d227 cover14p240 cover14p241

private theorem cover14p242 : Certified face14.2 face14.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover14p243 : Certified face14.2 face14.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover14p244 : Certified face14.2 face14.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover14d212 : Certified face14.2 face14.1 1 1 32 :=
  merge 1 1 32 cover14d213 cover14p242 cover14p243 cover14p244

private theorem cover14p245 : Certified face14.2 face14.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover14p246 : Certified face14.2 face14.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover14p247 : Certified face14.2 face14.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover14d211 : Certified face14.2 face14.1 1 1 16 :=
  merge 1 1 16 cover14d212 cover14p245 cover14p246 cover14p247

private theorem cover14p248 : Certified face14.2 face14.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover14p249 : Certified face14.2 face14.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover14p250 : Certified face14.2 face14.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover14d210 : Certified face14.2 face14.1 1 1 8 :=
  merge 1 1 8 cover14d211 cover14p248 cover14p249 cover14p250

private theorem cover14p251 : Certified face14.2 face14.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover14p252 : Certified face14.2 face14.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover14p253 : Certified face14.2 face14.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover14d209 : Certified face14.2 face14.1 1 1 4 :=
  merge 1 1 4 cover14d210 cover14p251 cover14p252 cover14p253

private theorem cover14p254 : Certified face14.2 face14.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover14p255 : Certified face14.2 face14.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover14p256 : Certified face14.2 face14.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover14d208 : Certified face14.2 face14.1 1 1 2 :=
  merge 1 1 2 cover14d209 cover14p254 cover14p255 cover14p256

private theorem cover14d0 : Certified face14.2 face14.1 0 0 1 :=
  merge 0 0 1 cover14d1 cover14d150 cover14d191 cover14d208

theorem cover14 : Certified face14.2 face14.1 0 0 1 := cover14d0

end Page.Affine.Box
