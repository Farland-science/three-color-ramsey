module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover03p2 : Certified face03.2 face03.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover03p3 : Certified face03.2 face03.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover03p4 : Certified face03.2 face03.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover03p6 : Certified face03.2 face03.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover03p7 : Certified face03.2 face03.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover03p8 : Certified face03.2 face03.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.box (-7) (-9) 32) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover03p10 : Certified face03.2 face03.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover03p12 : Certified face03.2 face03.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.split (.box (-27) (-15) 128) (.box (-27) (-13) 128) (.box (-25) (-15) 128) (.box (-25) (-13) 128)) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover03p13 : Certified face03.2 face03.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover03p14 : Certified face03.2 face03.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover03p16 : Certified face03.2 face03.1 (-11) (-3) 64 :=
  ⟨(.split (.split (.box (-47) (-15) 256) (.box (-47) (-13) 256) (.box (-45) (-15) 256) (.box (-45) (-13) 256)) (.box (-23) (-5) 128) (.split (.box (-43) (-15) 256) (.box (-43) (-13) 256) (.box (-41) (-15) 256) (.box (-41) (-13) 256)) (.split (.box (-43) (-11) 256) (.box (-43) (-9) 256) (.box (-41) (-11) 256) (.box (-41) (-9) 256))),by decide +kernel⟩

private theorem cover03p17 : Certified face03.2 face03.1 (-11) (-1) 64 :=
  ⟨(.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem cover03p18 : Certified face03.2 face03.1 (-9) (-3) 64 :=
  ⟨(.split (.split (.box (-39) (-15) 256) (.box (-39) (-13) 256) (.box (-37) (-15) 256) (.box (-37) (-13) 256)) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.split (.box (-35) (-15) 256) (.box (-35) (-13) 256) (.box (-33) (-15) 256) (.box (-33) (-13) 256)) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))),by decide +kernel⟩

private theorem cover03p19 : Certified face03.2 face03.1 (-9) (-1) 64 :=
  ⟨(.split (.split (.box (-39) (-7) 256) (.box (-39) (-5) 256) (.box (-37) (-7) 256) (.box (-37) (-5) 256)) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128)),by decide +kernel⟩

private theorem cover03d15 : Certified face03.2 face03.1 (-5) (-1) 32 :=
  merge (-5) (-1) 32 cover03p16 cover03p17 cover03p18 cover03p19

private theorem cover03d11 : Certified face03.2 face03.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover03p12 cover03p13 cover03p14 cover03d15

private theorem cover03p20 : Certified face03.2 face03.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.box (-7) (-9) 64) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover03p22 : Certified face03.2 face03.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover03p24 : Certified face03.2 face03.1 (-7) (-3) 64 :=
  ⟨(.split (.split (.box (-31) (-15) 256) (.box (-31) (-13) 256) (.box (-29) (-15) 256) (.box (-29) (-13) 256)) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover03p25 : Certified face03.2 face03.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.split (.box (-55) (-15) 512) (.box (-55) (-13) 512) (.box (-53) (-15) 512) (.box (-53) (-13) 512)) (.box (-27) (-5) 256) (.split (.box (-51) (-15) 512) (.box (-51) (-13) 512) (.box (-49) (-15) 512) (.box (-49) (-13) 512)) (.split (.box (-51) (-11) 512) (.box (-51) (-9) 512) (.box (-49) (-11) 512) (.box (-49) (-9) 512))) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover03p26 : Certified face03.2 face03.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover03p28 : Certified face03.2 face03.1 (-11) (-3) 128 :=
  ⟨(.split (.split (.box (-47) (-15) 512) (.box (-47) (-13) 512) (.box (-45) (-15) 512) (.box (-45) (-13) 512)) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.split (.box (-43) (-15) 512) (.box (-43) (-13) 512) (.box (-41) (-15) 512) (.box (-41) (-13) 512)) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.split (.box (-83) (-23) 1024) (.box (-83) (-21) 1024) (.box (-81) (-23) 1024) (.box (-81) (-21) 1024)) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover03p29 : Certified face03.2 face03.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover03p31 : Certified face03.2 face03.1 (-19) (-7) 256 :=
  ⟨(.split (.box (-39) (-15) 512) (.box (-39) (-13) 512) (.box (-37) (-15) 512) (.box (-37) (-13) 512)),by decide +kernel⟩

private theorem cover03p32 : Certified face03.2 face03.1 (-19) (-5) 256 :=
  ⟨(.split (.split (.box (-79) (-23) 1024) (.box (-79) (-21) 1024) (.box (-77) (-23) 1024) (.box (-77) (-21) 1024)) (.box (-39) (-9) 512) (.split (.box (-75) (-23) 1024) (.box (-75) (-21) 1024) (.box (-73) (-23) 1024) (.box (-73) (-21) 1024)) (.split (.box (-75) (-19) 1024) (.box (-75) (-17) 1024) (.box (-73) (-19) 1024) (.box (-73) (-17) 1024))),by decide +kernel⟩

private theorem cover03p33 : Certified face03.2 face03.1 (-17) (-7) 256 :=
  ⟨(.split (.box (-35) (-15) 512) (.box (-35) (-13) 512) (.box (-33) (-15) 512) (.box (-33) (-13) 512)),by decide +kernel⟩

private theorem cover03p34 : Certified face03.2 face03.1 (-17) (-5) 256 :=
  ⟨(.split (.split (.box (-71) (-23) 1024) (.box (-71) (-21) 1024) (.box (-69) (-23) 1024) (.box (-69) (-21) 1024)) (.split (.box (-71) (-19) 1024) (.box (-71) (-17) 1024) (.box (-69) (-19) 1024) (.box (-69) (-17) 1024)) (.split (.box (-67) (-23) 1024) (.box (-67) (-21) 1024) (.box (-65) (-23) 1024) (.box (-65) (-21) 1024)) (.split (.box (-67) (-19) 1024) (.box (-67) (-17) 1024) (.box (-65) (-19) 1024) (.box (-65) (-17) 1024))),by decide +kernel⟩

private theorem cover03d30 : Certified face03.2 face03.1 (-9) (-3) 128 :=
  merge (-9) (-3) 128 cover03p31 cover03p32 cover03p33 cover03p34

private theorem cover03p35 : Certified face03.2 face03.1 (-9) (-1) 128 :=
  ⟨(.split (.split (.box (-39) (-7) 512) (.box (-39) (-5) 512) (.box (-37) (-7) 512) (.box (-37) (-5) 512)) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.split (.box (-67) (-15) 1024) (.box (-67) (-13) 1024) (.box (-65) (-15) 1024) (.box (-65) (-13) 1024)) (.box (-33) (-5) 512)) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem cover03d27 : Certified face03.2 face03.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover03p28 cover03p29 cover03d30 cover03p35

private theorem cover03d23 : Certified face03.2 face03.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover03p24 cover03p25 cover03p26 cover03d27

private theorem cover03p36 : Certified face03.2 face03.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover03p38 : Certified face03.2 face03.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover03p41 : Certified face03.2 face03.1 (-15) (-7) 256 :=
  ⟨(.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)),by decide +kernel⟩

private theorem cover03p42 : Certified face03.2 face03.1 (-15) (-5) 256 :=
  ⟨(.split (.split (.box (-63) (-23) 1024) (.box (-63) (-21) 1024) (.box (-61) (-23) 1024) (.box (-61) (-21) 1024)) (.split (.box (-63) (-19) 1024) (.box (-63) (-17) 1024) (.box (-61) (-19) 1024) (.split (.box (-123) (-35) 2048) (.box (-123) (-33) 2048) (.box (-121) (-35) 2048) (.box (-121) (-33) 2048))) (.box (-29) (-11) 512) (.split (.box (-59) (-19) 1024) (.split (.box (-119) (-35) 2048) (.box (-119) (-33) 2048) (.box (-117) (-35) 2048) (.box (-117) (-33) 2048)) (.box (-57) (-19) 1024) (.split (.box (-115) (-35) 2048) (.box (-115) (-33) 2048) (.box (-113) (-35) 2048) (.box (-113) (-33) 2048)))),by decide +kernel⟩

private theorem cover03p43 : Certified face03.2 face03.1 (-13) (-7) 256 :=
  ⟨(.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)),by decide +kernel⟩

private theorem cover03p44 : Certified face03.2 face03.1 (-13) (-5) 256 :=
  ⟨(.split (.box (-27) (-11) 512) (.split (.box (-55) (-19) 1024) (.split (.box (-111) (-35) 2048) (.box (-111) (-33) 2048) (.box (-109) (-35) 2048) (.box (-109) (-33) 2048)) (.box (-53) (-19) 1024) (.split (.box (-107) (-35) 2048) (.box (-107) (-33) 2048) (.box (-105) (-35) 2048) (.box (-105) (-33) 2048))) (.box (-25) (-11) 512) (.split (.box (-51) (-19) 1024) (.split (.box (-103) (-35) 2048) (.box (-103) (-33) 2048) (.box (-101) (-35) 2048) (.box (-101) (-33) 2048)) (.box (-49) (-19) 1024) (.box (-49) (-17) 1024))),by decide +kernel⟩

private theorem cover03d40 : Certified face03.2 face03.1 (-7) (-3) 128 :=
  merge (-7) (-3) 128 cover03p41 cover03p42 cover03p43 cover03p44

private theorem cover03p46 : Certified face03.2 face03.1 (-15) (-3) 256 :=
  ⟨(.split (.split (.box (-63) (-15) 1024) (.box (-63) (-13) 1024) (.box (-61) (-15) 1024) (.box (-61) (-13) 1024)) (.box (-31) (-5) 512) (.split (.split (.box (-119) (-31) 2048) (.box (-119) (-29) 2048) (.box (-117) (-31) 2048) (.box (-117) (-29) 2048)) (.box (-59) (-13) 1024) (.split (.box (-115) (-31) 2048) (.box (-115) (-29) 2048) (.box (-113) (-31) 2048) (.box (-113) (-29) 2048)) (.box (-57) (-13) 1024)) (.box (-29) (-5) 512)),by decide +kernel⟩

private theorem cover03p47 : Certified face03.2 face03.1 (-15) (-1) 256 :=
  ⟨(.box (-15) (-1) 256),by decide +kernel⟩

private theorem cover03p48 : Certified face03.2 face03.1 (-13) (-3) 256 :=
  ⟨(.split (.split (.split (.box (-111) (-31) 2048) (.box (-111) (-29) 2048) (.box (-109) (-31) 2048) (.box (-109) (-29) 2048)) (.box (-55) (-13) 1024) (.split (.box (-107) (-31) 2048) (.box (-107) (-29) 2048) (.box (-105) (-31) 2048) (.box (-105) (-29) 2048)) (.box (-53) (-13) 1024)) (.box (-27) (-5) 512) (.split (.split (.box (-103) (-31) 2048) (.box (-103) (-29) 2048) (.box (-101) (-31) 2048) (.box (-101) (-29) 2048)) (.split (.box (-103) (-27) 2048) (.box (-103) (-25) 2048) (.box (-101) (-27) 2048) (.box (-101) (-25) 2048)) (.split (.box (-99) (-31) 2048) (.box (-99) (-29) 2048) (.box (-97) (-31) 2048) (.box (-97) (-29) 2048)) (.split (.box (-99) (-27) 2048) (.box (-99) (-25) 2048) (.box (-97) (-27) 2048) (.box (-97) (-25) 2048))) (.box (-25) (-5) 512)),by decide +kernel⟩

private theorem cover03p49 : Certified face03.2 face03.1 (-13) (-1) 256 :=
  ⟨(.box (-13) (-1) 256),by decide +kernel⟩

private theorem cover03d45 : Certified face03.2 face03.1 (-7) (-1) 128 :=
  merge (-7) (-1) 128 cover03p46 cover03p47 cover03p48 cover03p49

private theorem cover03p50 : Certified face03.2 face03.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.split (.box (-47) (-19) 1024) (.box (-47) (-17) 1024) (.box (-45) (-19) 1024) (.box (-45) (-17) 1024)) (.box (-21) (-11) 512) (.split (.box (-43) (-19) 1024) (.box (-43) (-17) 1024) (.box (-41) (-19) 1024) (.box (-41) (-17) 1024))) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.split (.box (-39) (-19) 1024) (.box (-39) (-17) 1024) (.box (-37) (-19) 1024) (.box (-37) (-17) 1024)) (.box (-17) (-11) 512) (.split (.box (-35) (-19) 1024) (.box (-35) (-17) 1024) (.box (-33) (-19) 1024) (.box (-33) (-17) 1024)))),by decide +kernel⟩

private theorem cover03p53 : Certified face03.2 face03.1 (-23) (-7) 512 :=
  ⟨(.split (.split (.box (-95) (-31) 2048) (.box (-95) (-29) 2048) (.box (-93) (-31) 2048) (.box (-93) (-29) 2048)) (.split (.box (-95) (-27) 2048) (.box (-95) (-25) 2048) (.box (-93) (-27) 2048) (.box (-93) (-25) 2048)) (.split (.box (-91) (-31) 2048) (.box (-91) (-29) 2048) (.box (-89) (-31) 2048) (.box (-89) (-29) 2048)) (.split (.box (-91) (-27) 2048) (.box (-91) (-25) 2048) (.box (-89) (-27) 2048) (.box (-89) (-25) 2048))),by decide +kernel⟩

private theorem cover03p54 : Certified face03.2 face03.1 (-23) (-5) 512 :=
  ⟨(.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)),by decide +kernel⟩

private theorem cover03p55 : Certified face03.2 face03.1 (-21) (-7) 512 :=
  ⟨(.split (.split (.box (-87) (-31) 2048) (.box (-87) (-29) 2048) (.box (-85) (-31) 2048) (.box (-85) (-29) 2048)) (.split (.box (-87) (-27) 2048) (.box (-87) (-25) 2048) (.box (-85) (-27) 2048) (.box (-85) (-25) 2048)) (.split (.box (-83) (-31) 2048) (.box (-83) (-29) 2048) (.box (-81) (-31) 2048) (.box (-81) (-29) 2048)) (.split (.box (-83) (-27) 2048) (.box (-83) (-25) 2048) (.box (-81) (-27) 2048) (.box (-81) (-25) 2048))),by decide +kernel⟩

private theorem cover03p56 : Certified face03.2 face03.1 (-21) (-5) 512 :=
  ⟨(.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.box (-41) (-11) 1024) (.box (-41) (-9) 1024)),by decide +kernel⟩

private theorem cover03d52 : Certified face03.2 face03.1 (-11) (-3) 256 :=
  merge (-11) (-3) 256 cover03p53 cover03p54 cover03p55 cover03p56

private theorem cover03p57 : Certified face03.2 face03.1 (-11) (-1) 256 :=
  ⟨(.box (-11) (-1) 256),by decide +kernel⟩

private theorem cover03p59 : Certified face03.2 face03.1 (-19) (-7) 512 :=
  ⟨(.split (.split (.box (-79) (-31) 2048) (.box (-79) (-29) 2048) (.box (-77) (-31) 2048) (.box (-77) (-29) 2048)) (.split (.box (-79) (-27) 2048) (.box (-79) (-25) 2048) (.box (-77) (-27) 2048) (.box (-77) (-25) 2048)) (.box (-37) (-15) 1024) (.split (.box (-75) (-27) 2048) (.box (-75) (-25) 2048) (.box (-73) (-27) 2048) (.box (-73) (-25) 2048))),by decide +kernel⟩

private theorem cover03p60 : Certified face03.2 face03.1 (-19) (-5) 512 :=
  ⟨(.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.split (.box (-75) (-23) 2048) (.box (-75) (-21) 2048) (.box (-73) (-23) 2048) (.box (-73) (-21) 2048)) (.box (-37) (-9) 1024)),by decide +kernel⟩

private theorem cover03p61 : Certified face03.2 face03.1 (-17) (-7) 512 :=
  ⟨(.split (.box (-35) (-15) 1024) (.split (.box (-71) (-27) 2048) (.box (-71) (-25) 2048) (.box (-69) (-27) 2048) (.box (-69) (-25) 2048)) (.box (-33) (-15) 1024) (.split (.box (-67) (-27) 2048) (.box (-67) (-25) 2048) (.box (-65) (-27) 2048) (.box (-65) (-25) 2048))),by decide +kernel⟩

private theorem cover03p62 : Certified face03.2 face03.1 (-17) (-5) 512 :=
  ⟨(.split (.split (.box (-71) (-23) 2048) (.box (-71) (-21) 2048) (.box (-69) (-23) 2048) (.box (-69) (-21) 2048)) (.box (-35) (-9) 1024) (.split (.box (-67) (-23) 2048) (.box (-67) (-21) 2048) (.box (-65) (-23) 2048) (.box (-65) (-21) 2048)) (.box (-33) (-9) 1024)),by decide +kernel⟩

private theorem cover03d58 : Certified face03.2 face03.1 (-9) (-3) 256 :=
  merge (-9) (-3) 256 cover03p59 cover03p60 cover03p61 cover03p62

private theorem cover03p63 : Certified face03.2 face03.1 (-9) (-1) 256 :=
  ⟨(.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover03d51 : Certified face03.2 face03.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover03d52 cover03p57 cover03d58 cover03p63

private theorem cover03d39 : Certified face03.2 face03.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover03d40 cover03d45 cover03p50 cover03d51

private theorem cover03p64 : Certified face03.2 face03.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover03p66 : Certified face03.2 face03.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover03p69 : Certified face03.2 face03.1 (-15) (-7) 512 :=
  ⟨(.split (.box (-31) (-15) 1024) (.split (.box (-63) (-27) 2048) (.box (-63) (-25) 2048) (.box (-61) (-27) 2048) (.box (-61) (-25) 2048)) (.box (-29) (-15) 1024) (.split (.box (-59) (-27) 2048) (.box (-59) (-25) 2048) (.box (-57) (-27) 2048) (.box (-57) (-25) 2048))),by decide +kernel⟩

private theorem cover03p70 : Certified face03.2 face03.1 (-15) (-5) 512 :=
  ⟨(.split (.split (.box (-63) (-23) 2048) (.box (-63) (-21) 2048) (.box (-61) (-23) 2048) (.box (-61) (-21) 2048)) (.box (-31) (-9) 1024) (.split (.box (-59) (-23) 2048) (.box (-59) (-21) 2048) (.box (-57) (-23) 2048) (.box (-57) (-21) 2048)) (.box (-29) (-9) 1024)),by decide +kernel⟩

private theorem cover03p71 : Certified face03.2 face03.1 (-13) (-7) 512 :=
  ⟨(.split (.box (-27) (-15) 1024) (.split (.box (-55) (-27) 2048) (.box (-55) (-25) 2048) (.box (-53) (-27) 2048) (.box (-53) (-25) 2048)) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)),by decide +kernel⟩

private theorem cover03p72 : Certified face03.2 face03.1 (-13) (-5) 512 :=
  ⟨(.split (.split (.box (-55) (-23) 2048) (.box (-55) (-21) 2048) (.box (-53) (-23) 2048) (.box (-53) (-21) 2048)) (.split (.box (-55) (-19) 2048) (.box (-55) (-17) 2048) (.box (-53) (-19) 2048) (.box (-53) (-17) 2048)) (.split (.box (-51) (-23) 2048) (.box (-51) (-21) 2048) (.box (-49) (-23) 2048) (.box (-49) (-21) 2048)) (.split (.box (-51) (-19) 2048) (.box (-51) (-17) 2048) (.box (-49) (-19) 2048) (.box (-49) (-17) 2048))),by decide +kernel⟩

private theorem cover03d68 : Certified face03.2 face03.1 (-7) (-3) 256 :=
  merge (-7) (-3) 256 cover03p69 cover03p70 cover03p71 cover03p72

private theorem cover03p73 : Certified face03.2 face03.1 (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.box (-25) (-7) 1024) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover03p75 : Certified face03.2 face03.1 (-11) (-7) 512 :=
  ⟨(.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)),by decide +kernel⟩

private theorem cover03p76 : Certified face03.2 face03.1 (-11) (-5) 512 :=
  ⟨(.split (.split (.box (-47) (-23) 2048) (.split (.box (-95) (-43) 4096) (.box (-95) (-41) 4096) (.box (-93) (-43) 4096) (.box (-93) (-41) 4096)) (.box (-45) (-23) 2048) (.box (-45) (-21) 2048)) (.split (.box (-47) (-19) 2048) (.box (-47) (-17) 2048) (.box (-45) (-19) 2048) (.box (-45) (-17) 2048)) (.split (.box (-43) (-23) 2048) (.box (-43) (-21) 2048) (.box (-41) (-23) 2048) (.box (-41) (-21) 2048)) (.split (.box (-43) (-19) 2048) (.box (-43) (-17) 2048) (.split (.box (-83) (-39) 4096) (.box (-83) (-37) 4096) (.box (-81) (-39) 4096) (.box (-81) (-37) 4096)) (.split (.box (-83) (-35) 4096) (.box (-83) (-33) 4096) (.box (-81) (-35) 4096) (.box (-81) (-33) 4096)))),by decide +kernel⟩

private theorem cover03p77 : Certified face03.2 face03.1 (-9) (-7) 512 :=
  ⟨(.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)),by decide +kernel⟩

private theorem cover03p79 : Certified face03.2 face03.1 (-19) (-11) 1024 :=
  ⟨(.split (.box (-39) (-23) 2048) (.box (-39) (-21) 2048) (.box (-37) (-23) 2048) (.box (-37) (-21) 2048)),by decide +kernel⟩

private theorem cover03p80 : Certified face03.2 face03.1 (-19) (-9) 1024 :=
  ⟨(.split (.split (.box (-79) (-39) 4096) (.box (-79) (-37) 4096) (.box (-77) (-39) 4096) (.box (-77) (-37) 4096)) (.split (.box (-79) (-35) 4096) (.box (-79) (-33) 4096) (.box (-77) (-35) 4096) (.box (-77) (-33) 4096)) (.split (.box (-75) (-39) 4096) (.box (-75) (-37) 4096) (.box (-73) (-39) 4096) (.box (-73) (-37) 4096)) (.split (.box (-75) (-35) 4096) (.box (-75) (-33) 4096) (.box (-73) (-35) 4096) (.box (-73) (-33) 4096))),by decide +kernel⟩

private theorem cover03p81 : Certified face03.2 face03.1 (-17) (-11) 1024 :=
  ⟨(.split (.box (-35) (-23) 2048) (.box (-35) (-21) 2048) (.box (-33) (-23) 2048) (.box (-33) (-21) 2048)),by decide +kernel⟩

private theorem cover03p82 : Certified face03.2 face03.1 (-17) (-9) 1024 :=
  ⟨(.split (.split (.box (-71) (-39) 4096) (.box (-71) (-37) 4096) (.box (-69) (-39) 4096) (.box (-69) (-37) 4096)) (.box (-35) (-17) 2048) (.box (-33) (-19) 2048) (.split (.box (-67) (-35) 4096) (.box (-67) (-33) 4096) (.box (-65) (-35) 4096) (.box (-65) (-33) 4096))),by decide +kernel⟩

private theorem cover03d78 : Certified face03.2 face03.1 (-9) (-5) 512 :=
  merge (-9) (-5) 512 cover03p79 cover03p80 cover03p81 cover03p82

private theorem cover03d74 : Certified face03.2 face03.1 (-5) (-3) 256 :=
  merge (-5) (-3) 256 cover03p75 cover03p76 cover03p77 cover03d78

private theorem cover03p83 : Certified face03.2 face03.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.split (.box (-39) (-15) 2048) (.box (-39) (-13) 2048) (.box (-37) (-15) 2048) (.box (-37) (-13) 2048)) (.box (-19) (-5) 1024) (.split (.box (-35) (-15) 2048) (.box (-35) (-13) 2048) (.box (-33) (-15) 2048) (.box (-33) (-13) 2048)) (.box (-17) (-5) 1024)) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem cover03d67 : Certified face03.2 face03.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover03d68 cover03p73 cover03d74 cover03p83

private theorem cover03p84 : Certified face03.2 face03.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover03p86 : Certified face03.2 face03.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.split (.box (-31) (-19) 2048) (.box (-31) (-17) 2048) (.box (-29) (-19) 2048) (.box (-29) (-17) 2048)) (.box (-13) (-11) 1024) (.split (.box (-27) (-19) 2048) (.box (-27) (-17) 2048) (.box (-25) (-19) 2048) (.box (-25) (-17) 2048))) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover03p88 : Certified face03.2 face03.1 (-7) (-3) 512 :=
  ⟨(.split (.split (.box (-31) (-15) 2048) (.box (-31) (-13) 2048) (.box (-29) (-15) 2048) (.box (-29) (-13) 2048)) (.box (-15) (-5) 1024) (.split (.box (-27) (-15) 2048) (.box (-27) (-13) 2048) (.box (-25) (-15) 2048) (.box (-25) (-13) 2048)) (.split (.box (-27) (-11) 2048) (.box (-27) (-9) 2048) (.box (-25) (-11) 2048) (.box (-25) (-9) 2048))),by decide +kernel⟩

private theorem cover03p89 : Certified face03.2 face03.1 (-7) (-1) 512 :=
  ⟨(.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)),by decide +kernel⟩

private theorem cover03p90 : Certified face03.2 face03.1 (-5) (-3) 512 :=
  ⟨(.split (.split (.box (-23) (-15) 2048) (.box (-23) (-13) 2048) (.box (-21) (-15) 2048) (.box (-21) (-13) 2048)) (.split (.box (-23) (-11) 2048) (.box (-23) (-9) 2048) (.box (-21) (-11) 2048) (.box (-21) (-9) 2048)) (.box (-9) (-7) 1024) (.split (.box (-19) (-11) 2048) (.box (-19) (-9) 2048) (.box (-17) (-11) 2048) (.box (-17) (-9) 2048))),by decide +kernel⟩

private theorem cover03p91 : Certified face03.2 face03.1 (-5) (-1) 512 :=
  ⟨(.split (.split (.box (-23) (-7) 2048) (.box (-23) (-5) 2048) (.box (-21) (-7) 2048) (.box (-21) (-5) 2048)) (.box (-11) (-1) 1024) (.split (.box (-19) (-7) 2048) (.box (-19) (-5) 2048) (.box (-17) (-7) 2048) (.box (-17) (-5) 2048)) (.split (.box (-19) (-3) 2048) (.box (-19) (-1) 2048) (.box (-17) (-3) 2048) (.box (-17) (-1) 2048))),by decide +kernel⟩

private theorem cover03d87 : Certified face03.2 face03.1 (-3) (-1) 256 :=
  merge (-3) (-1) 256 cover03p88 cover03p89 cover03p90 cover03p91

private theorem cover03p92 : Certified face03.2 face03.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover03p94 : Certified face03.2 face03.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover03p95 : Certified face03.2 face03.1 (-3) (-1) 512 :=
  ⟨(.split (.split (.box (-15) (-7) 2048) (.box (-15) (-5) 2048) (.box (-13) (-7) 2048) (.box (-13) (-5) 2048)) (.split (.box (-15) (-3) 2048) (.box (-15) (-1) 2048) (.box (-13) (-3) 2048) (.box (-13) (-1) 2048)) (.split (.box (-11) (-7) 2048) (.split (.box (-23) (-11) 4096) (.box (-23) (-9) 4096) (.box (-21) (-11) 4096) (.box (-21) (-9) 4096)) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.box (-19) (-9) 4096) (.box (-17) (-11) 4096) (.box (-17) (-9) 4096))) (.split (.split (.box (-23) (-7) 4096) (.box (-23) (-5) 4096) (.box (-21) (-7) 4096) (.box (-21) (-5) 4096)) (.box (-11) (-1) 2048) (.split (.box (-19) (-7) 4096) (.box (-19) (-5) 4096) (.box (-17) (-7) 4096) (.box (-17) (-5) 4096)) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover03p96 : Certified face03.2 face03.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover03p97 : Certified face03.2 face03.1 (-1) (-1) 512 :=
  ⟨(.split (.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.box (-5) (-5) 2048)) (.split (.split (.box (-15) (-7) 4096) (.box (-15) (-5) 4096) (.box (-13) (-7) 4096) (.box (-13) (-5) 4096)) (.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)) (.split (.box (-11) (-7) 4096) (.box (-11) (-5) 4096) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)) (.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.box (-9) (-3) 4096) (.box (-9) (-1) 4096))) (.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)) (.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048))),by decide +kernel⟩

private theorem cover03d93 : Certified face03.2 face03.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover03p94 cover03p95 cover03p96 cover03p97

private theorem cover03d85 : Certified face03.2 face03.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover03p86 cover03d87 cover03p92 cover03d93

private theorem cover03d65 : Certified face03.2 face03.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover03p66 cover03d67 cover03p84 cover03d85

private theorem cover03d37 : Certified face03.2 face03.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover03p38 cover03d39 cover03p64 cover03d65

private theorem cover03d21 : Certified face03.2 face03.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover03p22 cover03d23 cover03p36 cover03d37

private theorem cover03d9 : Certified face03.2 face03.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover03p10 cover03d11 cover03p20 cover03d21

private theorem cover03d5 : Certified face03.2 face03.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover03p6 cover03p7 cover03p8 cover03d9

private theorem cover03d1 : Certified face03.2 face03.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover03p2 cover03p3 cover03p4 cover03d5

private theorem cover03p99 : Certified face03.2 face03.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover03p100 : Certified face03.2 face03.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover03p102 : Certified face03.2 face03.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.box (-9) 1 32) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover03p103 : Certified face03.2 face03.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover03p105 : Certified face03.2 face03.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.split (.box (-27) 1 128) (.box (-27) 3 128) (.box (-25) 1 128) (.box (-25) 3 128)) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.split (.box (-35) 5 256) (.box (-35) 7 256) (.box (-33) 5 256) (.box (-33) 7 256))) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover03p106 : Certified face03.2 face03.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover03p109 : Certified face03.2 face03.1 (-7) 1 64 :=
  ⟨(.split (.box (-15) 1 128) (.split (.box (-31) 5 256) (.box (-31) 7 256) (.box (-29) 5 256) (.box (-29) 7 256)) (.box (-13) 1 128) (.split (.box (-27) 5 256) (.box (-27) 7 256) (.box (-25) 5 256) (.box (-25) 7 256))),by decide +kernel⟩

private theorem cover03p110 : Certified face03.2 face03.1 (-7) 3 64 :=
  ⟨(.box (-7) 3 64),by decide +kernel⟩

private theorem cover03p111 : Certified face03.2 face03.1 (-5) 1 64 :=
  ⟨(.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.split (.box (-43) 9 512) (.box (-43) 11 512) (.box (-41) 9 512) (.box (-41) 11 512)) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.split (.box (-39) 9 512) (.box (-39) 11 512) (.box (-37) 9 512) (.box (-37) 11 512)) (.split (.box (-39) 13 512) (.box (-39) 15 512) (.box (-37) 13 512) (.box (-37) 15 512)) (.split (.box (-35) 9 512) (.box (-35) 11 512) (.box (-33) 9 512) (.box (-33) 11 512)) (.split (.box (-35) 13 512) (.box (-35) 15 512) (.box (-33) 13 512) (.box (-33) 15 512)))),by decide +kernel⟩

private theorem cover03p112 : Certified face03.2 face03.1 (-5) 3 64 :=
  ⟨(.box (-5) 3 64),by decide +kernel⟩

private theorem cover03d108 : Certified face03.2 face03.1 (-3) 1 32 :=
  merge (-3) 1 32 cover03p109 cover03p110 cover03p111 cover03p112

private theorem cover03p113 : Certified face03.2 face03.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover03p115 : Certified face03.2 face03.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.split (.box (-31) 13 512) (.box (-31) 15 512) (.box (-29) 13 512) (.box (-29) 15 512)) (.box (-13) 5 256) (.split (.box (-27) 13 512) (.box (-27) 15 512) (.box (-25) 13 512) (.box (-25) 15 512))) (.split (.box (-11) 1 256) (.box (-11) 3 256) (.box (-9) 1 256) (.box (-9) 3 256)) (.split (.box (-11) 5 256) (.box (-11) 7 256) (.box (-9) 5 256) (.box (-9) 7 256))),by decide +kernel⟩

private theorem cover03p116 : Certified face03.2 face03.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover03p118 : Certified face03.2 face03.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.box (-7) 3 256) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512))),by decide +kernel⟩

private theorem cover03p119 : Certified face03.2 face03.1 (-3) 3 128 :=
  ⟨(.split (.box (-7) 5 256) (.box (-7) 7 256) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover03p121 : Certified face03.2 face03.1 (-3) 1 256 :=
  ⟨(.split (.split (.box (-15) 1 1024) (.box (-15) 3 1024) (.box (-13) 1 1024) (.box (-13) 3 1024)) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover03p122 : Certified face03.2 face03.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.split (.box (-11) 9 1024) (.box (-11) 11 1024) (.box (-9) 9 1024) (.box (-9) 11 1024)) (.split (.box (-11) 13 1024) (.box (-11) 15 1024) (.box (-9) 13 1024) (.box (-9) 15 1024))),by decide +kernel⟩

private theorem cover03p124 : Certified face03.2 face03.1 (-3) 1 512 :=
  ⟨(.split (.split (.box (-15) 1 2048) (.box (-15) 3 2048) (.box (-13) 1 2048) (.box (-13) 3 2048)) (.split (.box (-15) 5 2048) (.box (-15) 7 2048) (.box (-13) 5 2048) (.box (-13) 7 2048)) (.split (.box (-11) 1 2048) (.box (-11) 3 2048) (.box (-9) 1 2048) (.box (-9) 3 2048)) (.split (.box (-11) 5 2048) (.box (-11) 7 2048) (.box (-9) 5 2048) (.box (-9) 7 2048))),by decide +kernel⟩

private theorem cover03p125 : Certified face03.2 face03.1 (-3) 3 512 :=
  ⟨(.split (.split (.box (-15) 9 2048) (.box (-15) 11 2048) (.box (-13) 9 2048) (.box (-13) 11 2048)) (.split (.box (-15) 13 2048) (.box (-15) 15 2048) (.box (-13) 13 2048) (.box (-13) 15 2048)) (.split (.box (-11) 9 2048) (.box (-11) 11 2048) (.box (-9) 9 2048) (.box (-9) 11 2048)) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover03p127 : Certified face03.2 face03.1 (-3) 1 1024 :=
  ⟨(.split (.split (.box (-15) 1 4096) (.box (-15) 3 4096) (.box (-13) 1 4096) (.box (-13) 3 4096)) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.split (.box (-11) 5 4096) (.box (-11) 7 4096) (.box (-9) 5 4096) (.box (-9) 7 4096))),by decide +kernel⟩

private theorem cover03p128 : Certified face03.2 face03.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.split (.box (-11) 9 4096) (.box (-11) 11 4096) (.box (-9) 9 4096) (.box (-9) 11 4096)) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover03p129 : Certified face03.2 face03.1 (-1) 1 1024 :=
  ⟨(.split (.split (.box (-7) 1 4096) (.box (-7) 3 4096) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.box (-5) 5 4096) (.box (-5) 7 4096)) (.box (-1) 1 2048) (.split (.box (-3) 5 4096) (.box (-3) 7 4096) (.box (-1) 5 4096) (.box (-1) 7 4096))),by decide +kernel⟩

private theorem cover03p130 : Certified face03.2 face03.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.split (.box (-7) 13 4096) (.box (-7) 15 4096) (.box (-5) 13 4096) (.box (-5) 15 4096)) (.split (.box (-3) 9 4096) (.box (-3) 11 4096) (.box (-1) 9 4096) (.box (-1) 11 4096)) (.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.box (-1) 13 4096) (.box (-1) 15 4096))),by decide +kernel⟩

private theorem cover03d126 : Certified face03.2 face03.1 (-1) 1 512 :=
  merge (-1) 1 512 cover03p127 cover03p128 cover03p129 cover03p130

private theorem cover03p131 : Certified face03.2 face03.1 (-1) 3 512 :=
  ⟨(.split (.split (.box (-7) 9 2048) (.box (-7) 11 2048) (.box (-5) 9 2048) (.box (-5) 11 2048)) (.split (.box (-7) 13 2048) (.box (-7) 15 2048) (.box (-5) 13 2048) (.box (-5) 15 2048)) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover03d123 : Certified face03.2 face03.1 (-1) 1 256 :=
  merge (-1) 1 256 cover03p124 cover03p125 cover03d126 cover03p131

private theorem cover03p132 : Certified face03.2 face03.1 (-1) 3 256 :=
  ⟨(.split (.split (.split (.box (-15) 17 2048) (.box (-15) 19 2048) (.box (-13) 17 2048) (.box (-13) 19 2048)) (.box (-7) 11 1024) (.split (.box (-11) 17 2048) (.box (-11) 19 2048) (.box (-9) 17 2048) (.box (-9) 19 2048)) (.box (-5) 11 1024)) (.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)) (.split (.split (.box (-7) 17 2048) (.box (-7) 19 2048) (.box (-5) 17 2048) (.box (-5) 19 2048)) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.split (.box (-3) 21 2048) (.box (-3) 23 2048) (.box (-1) 21 2048) (.box (-1) 23 2048))) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover03d120 : Certified face03.2 face03.1 (-1) 1 128 :=
  merge (-1) 1 128 cover03p121 cover03p122 cover03d123 cover03p132

private theorem cover03p134 : Certified face03.2 face03.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.split (.box (-11) 17 1024) (.box (-11) 19 1024) (.box (-9) 17 1024) (.box (-9) 19 1024)) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover03p135 : Certified face03.2 face03.1 (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem cover03p136 : Certified face03.2 face03.1 (-1) 5 256 :=
  ⟨(.split (.split (.box (-7) 17 1024) (.box (-7) 19 1024) (.box (-5) 17 1024) (.box (-5) 19 1024)) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.split (.box (-3) 37 2048) (.box (-3) 39 2048) (.box (-1) 37 2048) (.box (-1) 39 2048))) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover03p137 : Certified face03.2 face03.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.split (.box (-3) 49 2048) (.box (-3) 51 2048) (.box (-1) 49 2048) (.box (-1) 51 2048)) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover03d133 : Certified face03.2 face03.1 (-1) 3 128 :=
  merge (-1) 3 128 cover03p134 cover03p135 cover03p136 cover03p137

private theorem cover03d117 : Certified face03.2 face03.1 (-1) 1 64 :=
  merge (-1) 1 64 cover03p118 cover03p119 cover03d120 cover03d133

private theorem cover03p138 : Certified face03.2 face03.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover03d114 : Certified face03.2 face03.1 (-1) 1 32 :=
  merge (-1) 1 32 cover03p115 cover03p116 cover03d117 cover03p138

private theorem cover03p139 : Certified face03.2 face03.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover03d107 : Certified face03.2 face03.1 (-1) 1 16 :=
  merge (-1) 1 16 cover03d108 cover03p113 cover03d114 cover03p139

private theorem cover03p140 : Certified face03.2 face03.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover03d104 : Certified face03.2 face03.1 (-1) 1 8 :=
  merge (-1) 1 8 cover03p105 cover03p106 cover03d107 cover03p140

private theorem cover03p141 : Certified face03.2 face03.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover03d101 : Certified face03.2 face03.1 (-1) 1 4 :=
  merge (-1) 1 4 cover03p102 cover03p103 cover03d104 cover03p141

private theorem cover03p142 : Certified face03.2 face03.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover03d98 : Certified face03.2 face03.1 (-1) 1 2 :=
  merge (-1) 1 2 cover03p99 cover03p100 cover03d101 cover03p142

private theorem cover03p144 : Certified face03.2 face03.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover03p146 : Certified face03.2 face03.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover03p148 : Certified face03.2 face03.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover03p150 : Certified face03.2 face03.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover03p151 : Certified face03.2 face03.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover03p152 : Certified face03.2 face03.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover03p153 : Certified face03.2 face03.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover03d149 : Certified face03.2 face03.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover03p150 cover03p151 cover03p152 cover03p153

private theorem cover03p154 : Certified face03.2 face03.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover03p155 : Certified face03.2 face03.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover03d147 : Certified face03.2 face03.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover03p148 cover03d149 cover03p154 cover03p155

private theorem cover03p156 : Certified face03.2 face03.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover03p157 : Certified face03.2 face03.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover03d145 : Certified face03.2 face03.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover03p146 cover03d147 cover03p156 cover03p157

private theorem cover03p158 : Certified face03.2 face03.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover03p159 : Certified face03.2 face03.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover03d143 : Certified face03.2 face03.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover03p144 cover03d145 cover03p158 cover03p159

private theorem cover03p168 : Certified face03.2 face03.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.box 1 5 2048) (.split (.box 1 13 4096) (.box 1 15 4096) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover03p169 : Certified face03.2 face03.1 1 3 512 :=
  ⟨(.split (.split (.split (.box 1 17 4096) (.box 1 19 4096) (.box 3 17 4096) (.box 3 19 4096)) (.split (.box 1 21 4096) (.box 1 23 4096) (.box 3 21 4096) (.box 3 23 4096)) (.box 3 9 2048) (.box 3 11 2048)) (.split (.box 1 13 2048) (.box 1 15 2048) (.box 3 13 2048) (.box 3 15 2048)) (.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)) (.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048))),by decide +kernel⟩

private theorem cover03p170 : Certified face03.2 face03.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover03p171 : Certified face03.2 face03.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover03d167 : Certified face03.2 face03.1 1 1 256 :=
  merge 1 1 256 cover03p168 cover03p169 cover03p170 cover03p171

private theorem cover03p173 : Certified face03.2 face03.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)) (.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover03p174 : Certified face03.2 face03.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover03p175 : Certified face03.2 face03.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover03p176 : Certified face03.2 face03.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover03d172 : Certified face03.2 face03.1 1 3 256 :=
  merge 1 3 256 cover03p173 cover03p174 cover03p175 cover03p176

private theorem cover03p177 : Certified face03.2 face03.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover03p178 : Certified face03.2 face03.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover03d166 : Certified face03.2 face03.1 1 1 128 :=
  merge 1 1 128 cover03d167 cover03d172 cover03p177 cover03p178

private theorem cover03p181 : Certified face03.2 face03.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover03p182 : Certified face03.2 face03.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover03p183 : Certified face03.2 face03.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover03p184 : Certified face03.2 face03.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.split (.box 9 45 2048) (.box 9 47 2048) (.box 11 45 2048) (.box 11 47 2048)) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover03d180 : Certified face03.2 face03.1 1 5 256 :=
  merge 1 5 256 cover03p181 cover03p182 cover03p183 cover03p184

private theorem cover03p186 : Certified face03.2 face03.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover03p187 : Certified face03.2 face03.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover03p188 : Certified face03.2 face03.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover03p189 : Certified face03.2 face03.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover03d185 : Certified face03.2 face03.1 1 7 256 :=
  merge 1 7 256 cover03p186 cover03p187 cover03p188 cover03p189

private theorem cover03p190 : Certified face03.2 face03.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover03p191 : Certified face03.2 face03.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover03d179 : Certified face03.2 face03.1 1 3 128 :=
  merge 1 3 128 cover03d180 cover03d185 cover03p190 cover03p191

private theorem cover03p192 : Certified face03.2 face03.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover03p193 : Certified face03.2 face03.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover03d165 : Certified face03.2 face03.1 1 1 64 :=
  merge 1 1 64 cover03d166 cover03d179 cover03p192 cover03p193

private theorem cover03p194 : Certified face03.2 face03.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.split (.box 5 33 1024) (.box 5 35 1024) (.box 7 33 1024) (.box 7 35 1024)) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover03p195 : Certified face03.2 face03.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover03p196 : Certified face03.2 face03.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover03d164 : Certified face03.2 face03.1 1 1 32 :=
  merge 1 1 32 cover03d165 cover03p194 cover03p195 cover03p196

private theorem cover03p197 : Certified face03.2 face03.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover03p198 : Certified face03.2 face03.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover03p199 : Certified face03.2 face03.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover03d163 : Certified face03.2 face03.1 1 1 16 :=
  merge 1 1 16 cover03d164 cover03p197 cover03p198 cover03p199

private theorem cover03p200 : Certified face03.2 face03.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover03p201 : Certified face03.2 face03.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover03p202 : Certified face03.2 face03.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover03d162 : Certified face03.2 face03.1 1 1 8 :=
  merge 1 1 8 cover03d163 cover03p200 cover03p201 cover03p202

private theorem cover03p203 : Certified face03.2 face03.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover03p204 : Certified face03.2 face03.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover03p205 : Certified face03.2 face03.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover03d161 : Certified face03.2 face03.1 1 1 4 :=
  merge 1 1 4 cover03d162 cover03p203 cover03p204 cover03p205

private theorem cover03p206 : Certified face03.2 face03.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover03p207 : Certified face03.2 face03.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover03p208 : Certified face03.2 face03.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover03d160 : Certified face03.2 face03.1 1 1 2 :=
  merge 1 1 2 cover03d161 cover03p206 cover03p207 cover03p208

private theorem cover03d0 : Certified face03.2 face03.1 0 0 1 :=
  merge 0 0 1 cover03d1 cover03d98 cover03d143 cover03d160

theorem cover03 : Certified face03.2 face03.1 0 0 1 := cover03d0

end Page.Affine.Box
