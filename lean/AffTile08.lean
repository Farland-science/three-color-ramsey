module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover08p2 : Certified face08.2 face08.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover08p3 : Certified face08.2 face08.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover08p4 : Certified face08.2 face08.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover08p6 : Certified face08.2 face08.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover08p7 : Certified face08.2 face08.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover08p8 : Certified face08.2 face08.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover08p10 : Certified face08.2 face08.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover08p12 : Certified face08.2 face08.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.box (-15) (-5) 64) (.box (-13) (-7) 64) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover08p13 : Certified face08.2 face08.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover08p14 : Certified face08.2 face08.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover08p16 : Certified face08.2 face08.1 (-11) (-3) 64 :=
  ⟨(.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)),by decide +kernel⟩

private theorem cover08p17 : Certified face08.2 face08.1 (-11) (-1) 64 :=
  ⟨(.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.split (.box (-43) (-7) 256) (.box (-43) (-5) 256) (.box (-41) (-7) 256) (.box (-41) (-5) 256)) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem cover08p18 : Certified face08.2 face08.1 (-9) (-3) 64 :=
  ⟨(.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))),by decide +kernel⟩

private theorem cover08p19 : Certified face08.2 face08.1 (-9) (-1) 64 :=
  ⟨(.split (.split (.box (-39) (-7) 256) (.box (-39) (-5) 256) (.box (-37) (-7) 256) (.box (-37) (-5) 256)) (.split (.box (-39) (-3) 256) (.box (-39) (-1) 256) (.box (-37) (-3) 256) (.box (-37) (-1) 256)) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.split (.box (-35) (-3) 256) (.box (-35) (-1) 256) (.box (-33) (-3) 256) (.box (-33) (-1) 256))),by decide +kernel⟩

private theorem cover08d15 : Certified face08.2 face08.1 (-5) (-1) 32 :=
  merge (-5) (-1) 32 cover08p16 cover08p17 cover08p18 cover08p19

private theorem cover08d11 : Certified face08.2 face08.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover08p12 cover08p13 cover08p14 cover08d15

private theorem cover08p20 : Certified face08.2 face08.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover08p22 : Certified face08.2 face08.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover08p24 : Certified face08.2 face08.1 (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover08p25 : Certified face08.2 face08.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.split (.box (-31) (-3) 256) (.box (-31) (-1) 256) (.box (-29) (-3) 256) (.box (-29) (-1) 256)) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.split (.box (-51) (-7) 512) (.box (-51) (-5) 512) (.box (-49) (-7) 512) (.box (-49) (-5) 512)) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover08p26 : Certified face08.2 face08.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover08p28 : Certified face08.2 face08.1 (-11) (-3) 128 :=
  ⟨(.split (.box (-23) (-7) 256) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.box (-21) (-7) 256) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover08p29 : Certified face08.2 face08.1 (-11) (-1) 128 :=
  ⟨(.split (.split (.box (-47) (-7) 512) (.box (-47) (-5) 512) (.box (-45) (-7) 512) (.box (-45) (-5) 512)) (.box (-23) (-1) 256) (.split (.box (-43) (-7) 512) (.box (-43) (-5) 512) (.box (-41) (-7) 512) (.box (-41) (-5) 512)) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover08p30 : Certified face08.2 face08.1 (-9) (-3) 128 :=
  ⟨(.split (.box (-19) (-7) 256) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.box (-17) (-7) 256) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem cover08p31 : Certified face08.2 face08.1 (-9) (-1) 128 :=
  ⟨(.split (.split (.box (-39) (-7) 512) (.box (-39) (-5) 512) (.box (-37) (-7) 512) (.box (-37) (-5) 512)) (.split (.box (-39) (-3) 512) (.box (-39) (-1) 512) (.box (-37) (-3) 512) (.box (-37) (-1) 512)) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.split (.box (-67) (-11) 1024) (.box (-67) (-9) 1024) (.box (-65) (-11) 1024) (.box (-65) (-9) 1024))) (.split (.box (-35) (-3) 512) (.box (-35) (-1) 512) (.box (-33) (-3) 512) (.box (-33) (-1) 512))),by decide +kernel⟩

private theorem cover08d27 : Certified face08.2 face08.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover08p28 cover08p29 cover08p30 cover08p31

private theorem cover08d23 : Certified face08.2 face08.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover08p24 cover08p25 cover08p26 cover08d27

private theorem cover08p32 : Certified face08.2 face08.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover08p34 : Certified face08.2 face08.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover08p36 : Certified face08.2 face08.1 (-7) (-3) 128 :=
  ⟨(.split (.box (-15) (-7) 256) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)) (.split (.box (-27) (-11) 512) (.box (-27) (-9) 512) (.box (-25) (-11) 512) (.box (-25) (-9) 512))),by decide +kernel⟩

private theorem cover08p38 : Certified face08.2 face08.1 (-15) (-3) 256 :=
  ⟨(.split (.box (-31) (-7) 512) (.split (.box (-63) (-11) 1024) (.box (-63) (-9) 1024) (.box (-61) (-11) 1024) (.box (-61) (-9) 1024)) (.box (-29) (-7) 512) (.split (.box (-59) (-11) 1024) (.box (-59) (-9) 1024) (.box (-57) (-11) 1024) (.box (-57) (-9) 1024))),by decide +kernel⟩

private theorem cover08p39 : Certified face08.2 face08.1 (-15) (-1) 256 :=
  ⟨(.split (.box (-31) (-3) 512) (.box (-31) (-1) 512) (.split (.box (-59) (-7) 1024) (.box (-59) (-5) 1024) (.box (-57) (-7) 1024) (.box (-57) (-5) 1024)) (.box (-29) (-1) 512)),by decide +kernel⟩

private theorem cover08p40 : Certified face08.2 face08.1 (-13) (-3) 256 :=
  ⟨(.split (.box (-27) (-7) 512) (.split (.box (-55) (-11) 1024) (.box (-55) (-9) 1024) (.box (-53) (-11) 1024) (.box (-53) (-9) 1024)) (.box (-25) (-7) 512) (.split (.box (-51) (-11) 1024) (.box (-51) (-9) 1024) (.box (-49) (-11) 1024) (.box (-49) (-9) 1024))),by decide +kernel⟩

private theorem cover08p42 : Certified face08.2 face08.1 (-27) (-3) 512 :=
  ⟨(.split (.split (.box (-111) (-15) 2048) (.box (-111) (-13) 2048) (.box (-109) (-15) 2048) (.box (-109) (-13) 2048)) (.box (-55) (-5) 1024) (.split (.box (-107) (-15) 2048) (.box (-107) (-13) 2048) (.box (-105) (-15) 2048) (.box (-105) (-13) 2048)) (.split (.box (-107) (-11) 2048) (.box (-107) (-9) 2048) (.box (-105) (-11) 2048) (.box (-105) (-9) 2048))),by decide +kernel⟩

private theorem cover08p43 : Certified face08.2 face08.1 (-27) (-1) 512 :=
  ⟨(.box (-27) (-1) 512),by decide +kernel⟩

private theorem cover08p45 : Certified face08.2 face08.1 (-51) (-7) 1024 :=
  ⟨(.split (.box (-103) (-15) 2048) (.box (-103) (-13) 2048) (.box (-101) (-15) 2048) (.split (.box (-203) (-27) 4096) (.box (-203) (-25) 4096) (.box (-201) (-27) 4096) (.box (-201) (-25) 4096))),by decide +kernel⟩

private theorem cover08p46 : Certified face08.2 face08.1 (-51) (-5) 1024 :=
  ⟨(.split (.box (-103) (-11) 2048) (.box (-103) (-9) 2048) (.split (.box (-203) (-23) 4096) (.box (-203) (-21) 4096) (.box (-201) (-23) 4096) (.box (-201) (-21) 4096)) (.box (-101) (-9) 2048)),by decide +kernel⟩

private theorem cover08p47 : Certified face08.2 face08.1 (-49) (-7) 1024 :=
  ⟨(.split (.box (-99) (-15) 2048) (.split (.box (-199) (-27) 4096) (.box (-199) (-25) 4096) (.box (-197) (-27) 4096) (.box (-197) (-25) 4096)) (.box (-97) (-15) 2048) (.split (.box (-195) (-27) 4096) (.split (.box (-391) (-51) 8192) (.box (-391) (-49) 8192) (.box (-389) (-51) 8192) (.box (-389) (-49) 8192)) (.box (-193) (-27) 4096) (.split (.box (-387) (-51) 8192) (.box (-387) (-49) 8192) (.box (-385) (-51) 8192) (.split (.box (-771) (-99) 16384) (.box (-771) (-97) 16384) (.box (-769) (-99) 16384) (.box (-769) (-97) 16384))))),by decide +kernel⟩

private theorem cover08p48 : Certified face08.2 face08.1 (-49) (-5) 1024 :=
  ⟨(.split (.split (.box (-199) (-23) 4096) (.box (-199) (-21) 4096) (.box (-197) (-23) 4096) (.box (-197) (-21) 4096)) (.box (-99) (-9) 2048) (.split (.split (.box (-391) (-47) 8192) (.box (-391) (-45) 8192) (.box (-389) (-47) 8192) (.box (-389) (-45) 8192)) (.box (-195) (-21) 4096) (.split (.box (-387) (-47) 8192) (.box (-387) (-45) 8192) (.split (.box (-771) (-95) 16384) (.box (-771) (-93) 16384) (.box (-769) (-95) 16384) (.box (-769) (-93) 16384)) (.box (-385) (-45) 8192)) (.box (-193) (-21) 4096)) (.box (-97) (-9) 2048)),by decide +kernel⟩

private theorem cover08d44 : Certified face08.2 face08.1 (-25) (-3) 512 :=
  merge (-25) (-3) 512 cover08p45 cover08p46 cover08p47 cover08p48

private theorem cover08p49 : Certified face08.2 face08.1 (-25) (-1) 512 :=
  ⟨(.box (-25) (-1) 512),by decide +kernel⟩

private theorem cover08d41 : Certified face08.2 face08.1 (-13) (-1) 256 :=
  merge (-13) (-1) 256 cover08p42 cover08p43 cover08d44 cover08p49

private theorem cover08d37 : Certified face08.2 face08.1 (-7) (-1) 128 :=
  merge (-7) (-1) 128 cover08p38 cover08p39 cover08p40 cover08d41

private theorem cover08p50 : Certified face08.2 face08.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.box (-23) (-9) 512) (.box (-21) (-11) 512) (.box (-21) (-9) 512)) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover08p52 : Certified face08.2 face08.1 (-11) (-3) 256 :=
  ⟨(.split (.box (-23) (-7) 512) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.split (.box (-43) (-15) 1024) (.box (-43) (-13) 1024) (.box (-41) (-15) 1024) (.box (-41) (-13) 1024)) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.box (-41) (-11) 1024) (.box (-41) (-9) 1024))),by decide +kernel⟩

private theorem cover08p56 : Certified face08.2 face08.1 (-95) (-15) 2048 :=
  ⟨(.box (-95) (-15) 2048),by decide +kernel⟩

private theorem cover08p57 : Certified face08.2 face08.1 (-95) (-13) 2048 :=
  ⟨(.split (.box (-191) (-27) 4096) (.split (.box (-383) (-51) 8192) (.split (.box (-767) (-99) 16384) (.box (-767) (-97) 16384) (.box (-765) (-99) 16384) (.box (-765) (-97) 16384)) (.box (-381) (-51) 8192) (.split (.box (-763) (-99) 16384) (.box (-763) (-97) 16384) (.box (-761) (-99) 16384) (.box (-761) (-97) 16384))) (.box (-189) (-27) 4096) (.split (.box (-379) (-51) 8192) (.split (.box (-759) (-99) 16384) (.box (-759) (-97) 16384) (.box (-757) (-99) 16384) (.box (-757) (-97) 16384)) (.box (-377) (-51) 8192) (.split (.box (-755) (-99) 16384) (.box (-755) (-97) 16384) (.box (-753) (-99) 16384) (.box (-753) (-97) 16384)))),by decide +kernel⟩

private theorem cover08p58 : Certified face08.2 face08.1 (-93) (-15) 2048 :=
  ⟨(.box (-93) (-15) 2048),by decide +kernel⟩

private theorem cover08p59 : Certified face08.2 face08.1 (-93) (-13) 2048 :=
  ⟨(.split (.box (-187) (-27) 4096) (.split (.box (-375) (-51) 8192) (.split (.box (-751) (-99) 16384) (.box (-751) (-97) 16384) (.box (-749) (-99) 16384) (.box (-749) (-97) 16384)) (.box (-373) (-51) 8192) (.box (-373) (-49) 8192)) (.box (-185) (-27) 4096) (.split (.box (-371) (-51) 8192) (.box (-371) (-49) 8192) (.box (-369) (-51) 8192) (.box (-369) (-49) 8192))),by decide +kernel⟩

private theorem cover08d55 : Certified face08.2 face08.1 (-47) (-7) 1024 :=
  merge (-47) (-7) 1024 cover08p56 cover08p57 cover08p58 cover08p59

private theorem cover08p61 : Certified face08.2 face08.1 (-95) (-11) 2048 :=
  ⟨(.split (.split (.split (.box (-767) (-95) 16384) (.box (-767) (-93) 16384) (.box (-765) (-95) 16384) (.box (-765) (-93) 16384)) (.box (-383) (-45) 8192) (.split (.box (-763) (-95) 16384) (.box (-763) (-93) 16384) (.box (-761) (-95) 16384) (.box (-761) (-93) 16384)) (.box (-381) (-45) 8192)) (.box (-191) (-21) 4096) (.split (.split (.box (-759) (-95) 16384) (.box (-759) (-93) 16384) (.box (-757) (-95) 16384) (.box (-757) (-93) 16384)) (.box (-379) (-45) 8192) (.split (.box (-755) (-95) 16384) (.box (-755) (-93) 16384) (.box (-753) (-95) 16384) (.box (-753) (-93) 16384)) (.box (-377) (-45) 8192)) (.box (-189) (-21) 4096)),by decide +kernel⟩

private theorem cover08p62 : Certified face08.2 face08.1 (-95) (-9) 2048 :=
  ⟨(.box (-95) (-9) 2048),by decide +kernel⟩

private theorem cover08p63 : Certified face08.2 face08.1 (-93) (-11) 2048 :=
  ⟨(.split (.split (.split (.box (-751) (-95) 16384) (.box (-751) (-93) 16384) (.box (-749) (-95) 16384) (.box (-749) (-93) 16384)) (.box (-375) (-45) 8192) (.box (-373) (-47) 8192) (.box (-373) (-45) 8192)) (.box (-187) (-21) 4096) (.split (.box (-371) (-47) 8192) (.box (-371) (-45) 8192) (.box (-369) (-47) 8192) (.box (-369) (-45) 8192)) (.box (-185) (-21) 4096)),by decide +kernel⟩

private theorem cover08p64 : Certified face08.2 face08.1 (-93) (-9) 2048 :=
  ⟨(.box (-93) (-9) 2048),by decide +kernel⟩

private theorem cover08d60 : Certified face08.2 face08.1 (-47) (-5) 1024 :=
  merge (-47) (-5) 1024 cover08p61 cover08p62 cover08p63 cover08p64

private theorem cover08p65 : Certified face08.2 face08.1 (-45) (-7) 1024 :=
  ⟨(.split (.box (-91) (-15) 2048) (.split (.box (-183) (-27) 4096) (.box (-183) (-25) 4096) (.box (-181) (-27) 4096) (.box (-181) (-25) 4096)) (.box (-89) (-15) 2048) (.split (.box (-179) (-27) 4096) (.box (-179) (-25) 4096) (.box (-177) (-27) 4096) (.box (-177) (-25) 4096))),by decide +kernel⟩

private theorem cover08p66 : Certified face08.2 face08.1 (-45) (-5) 1024 :=
  ⟨(.split (.split (.box (-183) (-23) 4096) (.box (-183) (-21) 4096) (.box (-181) (-23) 4096) (.box (-181) (-21) 4096)) (.box (-91) (-9) 2048) (.box (-89) (-11) 2048) (.box (-89) (-9) 2048)),by decide +kernel⟩

private theorem cover08d54 : Certified face08.2 face08.1 (-23) (-3) 512 :=
  merge (-23) (-3) 512 cover08d55 cover08d60 cover08p65 cover08p66

private theorem cover08p67 : Certified face08.2 face08.1 (-23) (-1) 512 :=
  ⟨(.box (-23) (-1) 512),by decide +kernel⟩

private theorem cover08p68 : Certified face08.2 face08.1 (-21) (-3) 512 :=
  ⟨(.split (.split (.box (-87) (-15) 2048) (.box (-87) (-13) 2048) (.box (-85) (-15) 2048) (.box (-85) (-13) 2048)) (.split (.box (-87) (-11) 2048) (.box (-87) (-9) 2048) (.box (-85) (-11) 2048) (.box (-85) (-9) 2048)) (.split (.box (-83) (-15) 2048) (.box (-83) (-13) 2048) (.box (-81) (-15) 2048) (.box (-81) (-13) 2048)) (.box (-41) (-5) 1024)),by decide +kernel⟩

private theorem cover08p69 : Certified face08.2 face08.1 (-21) (-1) 512 :=
  ⟨(.box (-21) (-1) 512),by decide +kernel⟩

private theorem cover08d53 : Certified face08.2 face08.1 (-11) (-1) 256 :=
  merge (-11) (-1) 256 cover08d54 cover08p67 cover08p68 cover08p69

private theorem cover08p70 : Certified face08.2 face08.1 (-9) (-3) 256 :=
  ⟨(.split (.split (.box (-39) (-15) 1024) (.box (-39) (-13) 1024) (.box (-37) (-15) 1024) (.box (-37) (-13) 1024)) (.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.box (-37) (-11) 1024) (.box (-37) (-9) 1024)) (.split (.box (-35) (-15) 1024) (.box (-35) (-13) 1024) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)) (.split (.box (-35) (-11) 1024) (.box (-35) (-9) 1024) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))),by decide +kernel⟩

private theorem cover08p71 : Certified face08.2 face08.1 (-9) (-1) 256 :=
  ⟨(.split (.split (.box (-39) (-7) 1024) (.box (-39) (-5) 1024) (.box (-37) (-7) 1024) (.box (-37) (-5) 1024)) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover08d51 : Certified face08.2 face08.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover08p52 cover08d53 cover08p70 cover08p71

private theorem cover08d35 : Certified face08.2 face08.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover08p36 cover08d37 cover08p50 cover08d51

private theorem cover08p72 : Certified face08.2 face08.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover08p74 : Certified face08.2 face08.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.split (.box (-19) (-19) 1024) (.box (-19) (-17) 1024) (.box (-17) (-19) 1024) (.box (-17) (-17) 1024)))),by decide +kernel⟩

private theorem cover08p76 : Certified face08.2 face08.1 (-7) (-3) 256 :=
  ⟨(.split (.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.box (-25) (-11) 1024) (.box (-25) (-9) 1024))),by decide +kernel⟩

private theorem cover08p77 : Certified face08.2 face08.1 (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.box (-13) (-3) 512) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover08p78 : Certified face08.2 face08.1 (-5) (-3) 256 :=
  ⟨(.split (.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)) (.split (.box (-23) (-11) 1024) (.box (-23) (-9) 1024) (.box (-21) (-11) 1024) (.box (-21) (-9) 1024)) (.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)) (.split (.box (-19) (-11) 1024) (.box (-19) (-9) 1024) (.box (-17) (-11) 1024) (.box (-17) (-9) 1024))),by decide +kernel⟩

private theorem cover08p79 : Certified face08.2 face08.1 (-5) (-1) 256 :=
  ⟨(.split (.box (-11) (-3) 512) (.box (-11) (-1) 512) (.box (-9) (-3) 512) (.box (-9) (-1) 512)),by decide +kernel⟩

private theorem cover08d75 : Certified face08.2 face08.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover08p76 cover08p77 cover08p78 cover08p79

private theorem cover08p80 : Certified face08.2 face08.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover08p82 : Certified face08.2 face08.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.box (-15) (-9) 1024) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover08p83 : Certified face08.2 face08.1 (-3) (-1) 256 :=
  ⟨(.split (.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)) (.box (-7) (-1) 512) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem cover08p84 : Certified face08.2 face08.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover08p86 : Certified face08.2 face08.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover08p87 : Certified face08.2 face08.1 (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.box (-9) (-5) 2048)) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.box (-9) (-3) 2048) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover08p88 : Certified face08.2 face08.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.box (-3) (-5) 1024) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover08p90 : Certified face08.2 face08.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover08p92 : Certified face08.2 face08.1 (-7) (-3) 2048 :=
  ⟨(.split (.box (-15) (-7) 4096) (.box (-15) (-5) 4096) (.split (.box (-27) (-15) 8192) (.box (-27) (-13) 8192) (.box (-25) (-15) 8192) (.box (-25) (-13) 8192)) (.box (-13) (-5) 4096)),by decide +kernel⟩

private theorem cover08p93 : Certified face08.2 face08.1 (-7) (-1) 2048 :=
  ⟨(.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)),by decide +kernel⟩

private theorem cover08p94 : Certified face08.2 face08.1 (-5) (-3) 2048 :=
  ⟨(.split (.box (-11) (-7) 4096) (.split (.box (-23) (-11) 8192) (.box (-23) (-9) 8192) (.box (-21) (-11) 8192) (.box (-21) (-9) 8192)) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)),by decide +kernel⟩

private theorem cover08p95 : Certified face08.2 face08.1 (-5) (-1) 2048 :=
  ⟨(.split (.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.box (-21) (-7) 8192) (.box (-21) (-5) 8192)) (.box (-11) (-1) 4096) (.split (.box (-19) (-7) 8192) (.split (.box (-39) (-11) 16384) (.box (-39) (-9) 16384) (.box (-37) (-11) 16384) (.box (-37) (-9) 16384)) (.box (-17) (-7) 8192) (.box (-17) (-5) 8192)) (.split (.split (.box (-39) (-7) 16384) (.box (-39) (-5) 16384) (.box (-37) (-7) 16384) (.box (-37) (-5) 16384)) (.box (-19) (-1) 8192) (.split (.box (-35) (-7) 16384) (.box (-35) (-5) 16384) (.box (-33) (-7) 16384) (.box (-33) (-5) 16384)) (.split (.box (-35) (-3) 16384) (.box (-35) (-1) 16384) (.box (-33) (-3) 16384) (.box (-33) (-1) 16384)))),by decide +kernel⟩

private theorem cover08d91 : Certified face08.2 face08.1 (-3) (-1) 1024 :=
  merge (-3) (-1) 1024 cover08p92 cover08p93 cover08p94 cover08p95

private theorem cover08p96 : Certified face08.2 face08.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover08p97 : Certified face08.2 face08.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.split (.box (-15) (-3) 8192) (.box (-15) (-1) 8192) (.box (-13) (-3) 8192) (.box (-13) (-1) 8192)) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover08d89 : Certified face08.2 face08.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover08p90 cover08d91 cover08p96 cover08p97

private theorem cover08d85 : Certified face08.2 face08.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover08p86 cover08p87 cover08p88 cover08d89

private theorem cover08d81 : Certified face08.2 face08.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover08p82 cover08p83 cover08p84 cover08d85

private theorem cover08d73 : Certified face08.2 face08.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover08p74 cover08d75 cover08p80 cover08d81

private theorem cover08d33 : Certified face08.2 face08.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover08p34 cover08d35 cover08p72 cover08d73

private theorem cover08d21 : Certified face08.2 face08.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover08p22 cover08d23 cover08p32 cover08d33

private theorem cover08d9 : Certified face08.2 face08.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover08p10 cover08d11 cover08p20 cover08d21

private theorem cover08d5 : Certified face08.2 face08.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover08p6 cover08p7 cover08p8 cover08d9

private theorem cover08d1 : Certified face08.2 face08.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover08p2 cover08p3 cover08p4 cover08d5

private theorem cover08p99 : Certified face08.2 face08.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover08p100 : Certified face08.2 face08.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover08p102 : Certified face08.2 face08.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.box (-5) 1 16) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover08p103 : Certified face08.2 face08.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover08p105 : Certified face08.2 face08.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover08p106 : Certified face08.2 face08.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover08p108 : Certified face08.2 face08.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.box (-11) 3 128) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover08p109 : Certified face08.2 face08.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover08p112 : Certified face08.2 face08.1 (-7) 1 128 :=
  ⟨(.split (.box (-15) 1 256) (.box (-15) 3 256) (.split (.box (-27) 1 512) (.box (-27) 3 512) (.box (-25) 1 512) (.box (-25) 3 512)) (.box (-13) 3 256)),by decide +kernel⟩

private theorem cover08p113 : Certified face08.2 face08.1 (-7) 3 128 :=
  ⟨(.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)),by decide +kernel⟩

private theorem cover08p114 : Certified face08.2 face08.1 (-5) 1 128 :=
  ⟨(.split (.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)) (.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.split (.box (-35) 5 1024) (.box (-35) 7 1024) (.box (-33) 5 1024) (.box (-33) 7 1024))) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))),by decide +kernel⟩

private theorem cover08p115 : Certified face08.2 face08.1 (-5) 3 128 :=
  ⟨(.split (.split (.box (-23) 9 512) (.box (-23) 11 512) (.box (-21) 9 512) (.box (-21) 11 512)) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.split (.box (-35) 17 1024) (.box (-35) 19 1024) (.box (-33) 17 1024) (.box (-33) 19 1024)) (.split (.box (-35) 21 1024) (.box (-35) 23 1024) (.box (-33) 21 1024) (.box (-33) 23 1024))) (.split (.box (-19) 13 512) (.box (-19) 15 512) (.box (-17) 13 512) (.box (-17) 15 512))),by decide +kernel⟩

private theorem cover08d111 : Certified face08.2 face08.1 (-3) 1 64 :=
  merge (-3) 1 64 cover08p112 cover08p113 cover08p114 cover08p115

private theorem cover08p116 : Certified face08.2 face08.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover08p120 : Certified face08.2 face08.1 (-15) 1 512 :=
  ⟨(.split (.box (-31) 1 1024) (.box (-31) 3 1024) (.box (-29) 1 1024) (.box (-29) 3 1024)),by decide +kernel⟩

private theorem cover08p121 : Certified face08.2 face08.1 (-15) 3 512 :=
  ⟨(.split (.box (-31) 5 1024) (.box (-31) 7 1024) (.box (-29) 5 1024) (.box (-29) 7 1024)),by decide +kernel⟩

private theorem cover08p122 : Certified face08.2 face08.1 (-13) 1 512 :=
  ⟨(.split (.box (-27) 1 1024) (.box (-27) 3 1024) (.box (-25) 1 1024) (.box (-25) 3 1024)),by decide +kernel⟩

private theorem cover08p124 : Certified face08.2 face08.1 (-27) 5 1024 :=
  ⟨(.split (.box (-55) 9 2048) (.box (-55) 11 2048) (.box (-53) 9 2048) (.box (-53) 11 2048)),by decide +kernel⟩

private theorem cover08p125 : Certified face08.2 face08.1 (-27) 7 1024 :=
  ⟨(.split (.box (-55) 13 2048) (.box (-55) 15 2048) (.box (-53) 13 2048) (.box (-53) 15 2048)),by decide +kernel⟩

private theorem cover08p127 : Certified face08.2 face08.1 (-51) 9 2048 :=
  ⟨(.box (-51) 9 2048),by decide +kernel⟩

private theorem cover08p128 : Certified face08.2 face08.1 (-51) 11 2048 :=
  ⟨(.split (.box (-103) 21 4096) (.box (-103) 23 4096) (.split (.box (-203) 41 8192) (.box (-203) 43 8192) (.box (-201) 41 8192) (.box (-201) 43 8192)) (.split (.box (-203) 45 8192) (.box (-203) 47 8192) (.box (-201) 45 8192) (.box (-201) 47 8192))),by decide +kernel⟩

private theorem cover08p129 : Certified face08.2 face08.1 (-49) 9 2048 :=
  ⟨(.box (-49) 9 2048),by decide +kernel⟩

private theorem cover08p131 : Certified face08.2 face08.1 (-99) 21 4096 :=
  ⟨(.split (.box (-199) 41 8192) (.box (-199) 43 8192) (.box (-197) 41 8192) (.box (-197) 43 8192)),by decide +kernel⟩

private theorem cover08p132 : Certified face08.2 face08.1 (-99) 23 4096 :=
  ⟨(.split (.split (.box (-399) 89 16384) (.box (-399) 91 16384) (.box (-397) 89 16384) (.split (.box (-795) 181 32768) (.box (-795) 183 32768) (.box (-793) 181 32768) (.box (-793) 183 32768))) (.split (.box (-399) 93 16384) (.box (-399) 95 16384) (.split (.box (-795) 185 32768) (.box (-795) 187 32768) (.box (-793) 185 32768) (.box (-793) 187 32768)) (.box (-397) 95 16384)) (.split (.box (-395) 89 16384) (.split (.box (-791) 181 32768) (.box (-791) 183 32768) (.box (-789) 181 32768) (.box (-789) 183 32768)) (.box (-393) 89 16384) (.box (-393) 91 16384)) (.split (.split (.box (-791) 185 32768) (.box (-791) 187 32768) (.box (-789) 185 32768) (.box (-789) 187 32768)) (.box (-395) 95 16384) (.box (-393) 93 16384) (.box (-393) 95 16384))),by decide +kernel⟩

private theorem cover08p133 : Certified face08.2 face08.1 (-97) 21 4096 :=
  ⟨(.box (-97) 21 4096),by decide +kernel⟩

private theorem cover08p134 : Certified face08.2 face08.1 (-97) 23 4096 :=
  ⟨(.split (.box (-195) 45 8192) (.box (-195) 47 8192) (.box (-193) 45 8192) (.box (-193) 47 8192)),by decide +kernel⟩

private theorem cover08d130 : Certified face08.2 face08.1 (-49) 11 2048 :=
  merge (-49) 11 2048 cover08p131 cover08p132 cover08p133 cover08p134

private theorem cover08d126 : Certified face08.2 face08.1 (-25) 5 1024 :=
  merge (-25) 5 1024 cover08p127 cover08p128 cover08p129 cover08d130

private theorem cover08p135 : Certified face08.2 face08.1 (-25) 7 1024 :=
  ⟨(.split (.split (.box (-103) 25 4096) (.box (-103) 27 4096) (.box (-101) 25 4096) (.box (-101) 27 4096)) (.box (-51) 15 2048) (.split (.split (.box (-199) 49 8192) (.box (-199) 51 8192) (.box (-197) 49 8192) (.box (-197) 51 8192)) (.box (-99) 27 4096) (.split (.box (-195) 49 8192) (.box (-195) 51 8192) (.box (-193) 49 8192) (.box (-193) 51 8192)) (.box (-97) 27 4096)) (.box (-49) 15 2048)),by decide +kernel⟩

private theorem cover08d123 : Certified face08.2 face08.1 (-13) 3 512 :=
  merge (-13) 3 512 cover08p124 cover08p125 cover08d126 cover08p135

private theorem cover08d119 : Certified face08.2 face08.1 (-7) 1 256 :=
  merge (-7) 1 256 cover08p120 cover08p121 cover08p122 cover08d123

private theorem cover08p136 : Certified face08.2 face08.1 (-7) 3 256 :=
  ⟨(.split (.box (-15) 5 512) (.box (-15) 7 512) (.split (.box (-27) 9 1024) (.box (-27) 11 1024) (.box (-25) 9 1024) (.box (-25) 11 1024)) (.split (.box (-27) 13 1024) (.box (-27) 15 1024) (.box (-25) 13 1024) (.box (-25) 15 1024))),by decide +kernel⟩

private theorem cover08p137 : Certified face08.2 face08.1 (-5) 1 256 :=
  ⟨(.split (.split (.box (-23) 1 1024) (.box (-23) 3 1024) (.box (-21) 1 1024) (.box (-21) 3 1024)) (.split (.split (.box (-47) 9 2048) (.split (.box (-95) 21 4096) (.box (-95) 23 4096) (.box (-93) 21 4096) (.box (-93) 23 4096)) (.box (-45) 9 2048) (.box (-45) 11 2048)) (.split (.split (.box (-95) 25 4096) (.box (-95) 27 4096) (.box (-93) 25 4096) (.box (-93) 27 4096)) (.box (-47) 15 2048) (.box (-45) 13 2048) (.box (-45) 15 2048)) (.box (-21) 5 1024) (.box (-21) 7 1024)) (.box (-9) 1 512) (.box (-9) 3 512)),by decide +kernel⟩

private theorem cover08p138 : Certified face08.2 face08.1 (-5) 3 256 :=
  ⟨(.split (.split (.box (-23) 9 1024) (.box (-23) 11 1024) (.box (-21) 9 1024) (.box (-21) 11 1024)) (.split (.box (-23) 13 1024) (.box (-23) 15 1024) (.box (-21) 13 1024) (.box (-21) 15 1024)) (.split (.box (-19) 9 1024) (.box (-19) 11 1024) (.box (-17) 9 1024) (.box (-17) 11 1024)) (.box (-9) 7 512)),by decide +kernel⟩

private theorem cover08d118 : Certified face08.2 face08.1 (-3) 1 128 :=
  merge (-3) 1 128 cover08d119 cover08p136 cover08p137 cover08p138

private theorem cover08p139 : Certified face08.2 face08.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.split (.box (-31) 21 1024) (.box (-31) 23 1024) (.box (-29) 21 1024) (.box (-29) 23 1024)) (.split (.box (-27) 17 1024) (.box (-27) 19 1024) (.box (-25) 17 1024) (.box (-25) 19 1024)) (.box (-13) 11 512)) (.box (-7) 7 256) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover08p141 : Certified face08.2 face08.1 (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.box (-5) 3 512)),by decide +kernel⟩

private theorem cover08p142 : Certified face08.2 face08.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem cover08p144 : Certified face08.2 face08.1 (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem cover08p145 : Certified face08.2 face08.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover08p147 : Certified face08.2 face08.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.split (.box (-19) 1 8192) (.box (-19) 3 8192) (.split (.box (-35) 1 16384) (.box (-35) 3 16384) (.box (-33) 1 16384) (.box (-33) 3 16384)) (.box (-17) 3 8192)) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem cover08p148 : Certified face08.2 face08.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover08p151 : Certified face08.2 face08.1 (-7) 1 4096 :=
  ⟨(.split (.split (.box (-31) 1 16384) (.split (.box (-63) 5 32768) (.box (-63) 7 32768) (.box (-61) 5 32768) (.box (-61) 7 32768)) (.box (-29) 1 16384) (.box (-29) 3 16384)) (.split (.split (.box (-63) 9 32768) (.box (-63) 11 32768) (.box (-61) 9 32768) (.box (-61) 11 32768)) (.box (-31) 7 16384) (.split (.box (-59) 9 32768) (.box (-59) 11 32768) (.box (-57) 9 32768) (.box (-57) 11 32768)) (.split (.box (-59) 13 32768) (.box (-59) 15 32768) (.box (-57) 13 32768) (.box (-57) 15 32768))) (.box (-13) 1 8192) (.split (.box (-27) 5 16384) (.box (-27) 7 16384) (.box (-25) 5 16384) (.box (-25) 7 16384))),by decide +kernel⟩

private theorem cover08p153 : Certified face08.2 face08.1 (-15) 5 8192 :=
  ⟨(.split (.box (-31) 9 16384) (.box (-31) 11 16384) (.split (.box (-59) 17 32768) (.box (-59) 19 32768) (.split (.box (-115) 33 65536) (.box (-115) 35 65536) (.box (-113) 33 65536) (.box (-113) 35 65536)) (.box (-57) 19 32768)) (.box (-29) 11 16384)),by decide +kernel⟩

private theorem cover08p154 : Certified face08.2 face08.1 (-15) 7 8192 :=
  ⟨(.box (-15) 7 8192),by decide +kernel⟩

private theorem cover08p155 : Certified face08.2 face08.1 (-13) 5 8192 :=
  ⟨(.split (.split (.box (-55) 17 32768) (.split (.box (-111) 37 65536) (.box (-111) 39 65536) (.box (-109) 37 65536) (.box (-109) 39 65536)) (.box (-53) 17 32768) (.box (-53) 19 32768)) (.split (.split (.box (-111) 41 65536) (.box (-111) 43 65536) (.box (-109) 41 65536) (.box (-109) 43 65536)) (.box (-55) 23 32768) (.split (.box (-107) 41 65536) (.box (-107) 43 65536) (.box (-105) 41 65536) (.box (-105) 43 65536)) (.split (.box (-107) 45 65536) (.box (-107) 47 65536) (.box (-105) 45 65536) (.box (-105) 47 65536))) (.box (-25) 9 16384) (.split (.box (-51) 21 32768) (.box (-51) 23 32768) (.box (-49) 21 32768) (.box (-49) 23 32768))),by decide +kernel⟩

private theorem cover08p157 : Certified face08.2 face08.1 (-27) 13 16384 :=
  ⟨(.split (.box (-55) 25 32768) (.box (-55) 27 32768) (.split (.box (-107) 49 65536) (.box (-107) 51 65536) (.box (-105) 49 65536) (.box (-105) 51 65536)) (.box (-53) 27 32768)),by decide +kernel⟩

private theorem cover08p158 : Certified face08.2 face08.1 (-27) 15 16384 :=
  ⟨(.box (-27) 15 16384),by decide +kernel⟩

private theorem cover08p159 : Certified face08.2 face08.1 (-25) 13 16384 :=
  ⟨(.split (.split (.box (-103) 49 65536) (.split (.box (-207) 101 131072) (.box (-207) 103 131072) (.box (-205) 101 131072) (.box (-205) 103 131072)) (.box (-101) 49 65536) (.box (-101) 51 65536)) (.split (.split (.box (-207) 105 131072) (.box (-207) 107 131072) (.box (-205) 105 131072) (.box (-205) 107 131072)) (.box (-103) 55 65536) (.split (.box (-203) 105 131072) (.box (-203) 107 131072) (.box (-201) 105 131072) (.box (-201) 107 131072)) (.split (.box (-203) 109 131072) (.box (-203) 111 131072) (.box (-201) 109 131072) (.box (-201) 111 131072))) (.box (-49) 25 32768) (.split (.box (-99) 53 65536) (.box (-99) 55 65536) (.box (-97) 53 65536) (.box (-97) 55 65536))),by decide +kernel⟩

private theorem cover08p161 : Certified face08.2 face08.1 (-51) 29 32768 :=
  ⟨(.split (.box (-103) 57 65536) (.box (-103) 59 65536) (.split (.box (-203) 113 131072) (.box (-203) 115 131072) (.box (-201) 113 131072) (.box (-201) 115 131072)) (.box (-101) 59 65536)),by decide +kernel⟩

private theorem cover08p162 : Certified face08.2 face08.1 (-51) 31 32768 :=
  ⟨(.box (-51) 31 32768),by decide +kernel⟩

private theorem cover08p163 : Certified face08.2 face08.1 (-49) 29 32768 :=
  ⟨(.split (.split (.box (-199) 113 131072) (.box (-199) 115 131072) (.box (-197) 113 131072) (.box (-197) 115 131072)) (.split (.box (-199) 117 131072) (.box (-199) 119 131072) (.box (-197) 117 131072) (.box (-197) 119 131072)) (.box (-97) 57 65536) (.split (.box (-195) 117 131072) (.box (-195) 119 131072) (.box (-193) 117 131072) (.box (-193) 119 131072))),by decide +kernel⟩

private theorem cover08p164 : Certified face08.2 face08.1 (-49) 31 32768 :=
  ⟨(.split (.split (.box (-199) 121 131072) (.box (-199) 123 131072) (.box (-197) 121 131072) (.box (-197) 123 131072)) (.box (-99) 63 65536) (.split (.box (-195) 121 131072) (.box (-195) 123 131072) (.box (-193) 121 131072) (.box (-193) 123 131072)) (.split (.box (-195) 125 131072) (.box (-195) 127 131072) (.box (-193) 125 131072) (.box (-193) 127 131072))),by decide +kernel⟩

private theorem cover08d160 : Certified face08.2 face08.1 (-25) 15 16384 :=
  merge (-25) 15 16384 cover08p161 cover08p162 cover08p163 cover08p164

private theorem cover08d156 : Certified face08.2 face08.1 (-13) 7 8192 :=
  merge (-13) 7 8192 cover08p157 cover08p158 cover08p159 cover08d160

private theorem cover08d152 : Certified face08.2 face08.1 (-7) 3 4096 :=
  merge (-7) 3 4096 cover08p153 cover08p154 cover08p155 cover08d156

private theorem cover08p165 : Certified face08.2 face08.1 (-5) 1 4096 :=
  ⟨(.box (-5) 1 4096),by decide +kernel⟩

private theorem cover08p166 : Certified face08.2 face08.1 (-5) 3 4096 :=
  ⟨(.split (.box (-11) 5 8192) (.split (.box (-23) 13 16384) (.split (.box (-47) 29 32768) (.split (.box (-95) 61 65536) (.split (.box (-191) 125 131072) (.box (-191) 127 131072) (.box (-189) 125 131072) (.box (-189) 127 131072)) (.box (-93) 61 65536) (.box (-93) 63 65536)) (.box (-45) 29 32768) (.box (-45) 31 32768)) (.box (-21) 13 16384) (.box (-21) 15 16384)) (.box (-9) 5 8192) (.box (-9) 7 8192)),by decide +kernel⟩

private theorem cover08d150 : Certified face08.2 face08.1 (-3) 1 2048 :=
  merge (-3) 1 2048 cover08p151 cover08d152 cover08p165 cover08p166

private theorem cover08p168 : Certified face08.2 face08.1 (-7) 5 4096 :=
  ⟨(.split (.box (-15) 9 8192) (.box (-15) 11 8192) (.split (.box (-27) 17 16384) (.box (-27) 19 16384) (.split (.box (-51) 33 32768) (.box (-51) 35 32768) (.split (.box (-99) 65 65536) (.box (-99) 67 65536) (.box (-97) 65 65536) (.box (-97) 67 65536)) (.box (-49) 35 32768)) (.box (-25) 19 16384)) (.box (-13) 11 8192)),by decide +kernel⟩

private theorem cover08p169 : Certified face08.2 face08.1 (-7) 7 4096 :=
  ⟨(.box (-7) 7 4096),by decide +kernel⟩

private theorem cover08p172 : Certified face08.2 face08.1 (-23) 17 16384 :=
  ⟨(.split (.split (.split (.box (-191) 129 131072) (.box (-191) 131 131072) (.box (-189) 129 131072) (.box (-189) 131 131072)) (.split (.box (-191) 133 131072) (.box (-191) 135 131072) (.box (-189) 133 131072) (.box (-189) 135 131072)) (.box (-93) 65 65536) (.split (.box (-187) 133 131072) (.box (-187) 135 131072) (.box (-185) 133 131072) (.box (-185) 135 131072))) (.split (.box (-95) 69 65536) (.box (-95) 71 65536) (.split (.box (-187) 137 131072) (.box (-187) 139 131072) (.box (-185) 137 131072) (.box (-185) 139 131072)) (.box (-93) 71 65536)) (.box (-45) 33 32768) (.split (.box (-91) 69 65536) (.split (.box (-183) 141 131072) (.box (-183) 143 131072) (.box (-181) 141 131072) (.box (-181) 143 131072)) (.box (-89) 69 65536) (.box (-89) 71 65536))),by decide +kernel⟩

private theorem cover08p173 : Certified face08.2 face08.1 (-23) 19 16384 :=
  ⟨(.split (.box (-47) 37 32768) (.box (-47) 39 32768) (.split (.box (-91) 73 65536) (.box (-91) 75 65536) (.box (-89) 73 65536) (.box (-89) 75 65536)) (.split (.box (-91) 77 65536) (.box (-91) 79 65536) (.box (-89) 77 65536) (.box (-89) 79 65536))),by decide +kernel⟩

private theorem cover08p174 : Certified face08.2 face08.1 (-21) 17 16384 :=
  ⟨(.box (-21) 17 16384),by decide +kernel⟩

private theorem cover08p175 : Certified face08.2 face08.1 (-21) 19 16384 :=
  ⟨(.split (.box (-43) 37 32768) (.split (.box (-87) 77 65536) (.box (-87) 79 65536) (.box (-85) 77 65536) (.box (-85) 79 65536)) (.box (-41) 37 32768) (.box (-41) 39 32768)),by decide +kernel⟩

private theorem cover08d171 : Certified face08.2 face08.1 (-11) 9 8192 :=
  merge (-11) 9 8192 cover08p172 cover08p173 cover08p174 cover08p175

private theorem cover08p176 : Certified face08.2 face08.1 (-11) 11 8192 :=
  ⟨(.split (.split (.box (-47) 41 32768) (.box (-47) 43 32768) (.box (-45) 41 32768) (.box (-45) 43 32768)) (.box (-23) 23 16384) (.split (.split (.box (-87) 81 65536) (.box (-87) 83 65536) (.box (-85) 81 65536) (.box (-85) 83 65536)) (.split (.box (-87) 85 65536) (.box (-87) 87 65536) (.box (-85) 85 65536) (.box (-85) 87 65536)) (.box (-41) 41 32768) (.split (.box (-83) 85 65536) (.box (-83) 87 65536) (.box (-81) 85 65536) (.box (-81) 87 65536))) (.split (.box (-43) 45 32768) (.box (-43) 47 32768) (.split (.box (-83) 89 65536) (.box (-83) 91 65536) (.box (-81) 89 65536) (.box (-81) 91 65536)) (.box (-41) 47 32768))),by decide +kernel⟩

private theorem cover08p177 : Certified face08.2 face08.1 (-9) 9 8192 :=
  ⟨(.box (-9) 9 8192),by decide +kernel⟩

private theorem cover08p178 : Certified face08.2 face08.1 (-9) 11 8192 :=
  ⟨(.split (.box (-19) 21 16384) (.split (.box (-39) 45 32768) (.box (-39) 47 32768) (.box (-37) 45 32768) (.box (-37) 47 32768)) (.box (-17) 21 16384) (.box (-17) 23 16384)),by decide +kernel⟩

private theorem cover08d170 : Certified face08.2 face08.1 (-5) 5 4096 :=
  merge (-5) 5 4096 cover08d171 cover08p176 cover08p177 cover08p178

private theorem cover08p179 : Certified face08.2 face08.1 (-5) 7 4096 :=
  ⟨(.split (.split (.box (-23) 25 16384) (.box (-23) 27 16384) (.box (-21) 25 16384) (.box (-21) 27 16384)) (.box (-11) 15 8192) (.split (.split (.box (-39) 49 32768) (.box (-39) 51 32768) (.box (-37) 49 32768) (.box (-37) 51 32768)) (.split (.box (-39) 53 32768) (.box (-39) 55 32768) (.box (-37) 53 32768) (.box (-37) 55 32768)) (.box (-17) 25 16384) (.split (.box (-35) 53 32768) (.box (-35) 55 32768) (.box (-33) 53 32768) (.box (-33) 55 32768))) (.split (.box (-19) 29 16384) (.box (-19) 31 16384) (.split (.box (-35) 57 32768) (.box (-35) 59 32768) (.box (-33) 57 32768) (.box (-33) 59 32768)) (.split (.box (-35) 61 32768) (.box (-35) 63 32768) (.box (-33) 61 32768) (.box (-33) 63 32768)))),by decide +kernel⟩

private theorem cover08d167 : Certified face08.2 face08.1 (-3) 3 2048 :=
  merge (-3) 3 2048 cover08p168 cover08p169 cover08d170 cover08p179

private theorem cover08p180 : Certified face08.2 face08.1 (-1) 1 2048 :=
  ⟨(.split (.box (-3) 1 4096) (.box (-3) 3 4096) (.box (-1) 1 4096) (.box (-1) 3 4096)),by decide +kernel⟩

private theorem cover08p181 : Certified face08.2 face08.1 (-1) 3 2048 :=
  ⟨(.split (.box (-3) 5 4096) (.split (.box (-7) 13 8192) (.split (.box (-15) 29 16384) (.split (.box (-31) 61 32768) (.box (-31) 63 32768) (.box (-29) 61 32768) (.box (-29) 63 32768)) (.box (-13) 29 16384) (.box (-13) 31 16384)) (.box (-5) 13 8192) (.box (-5) 15 8192)) (.box (-1) 5 4096) (.box (-1) 7 4096)),by decide +kernel⟩

private theorem cover08d149 : Certified face08.2 face08.1 (-1) 1 1024 :=
  merge (-1) 1 1024 cover08d150 cover08d167 cover08p180 cover08p181

private theorem cover08p183 : Certified face08.2 face08.1 (-3) 5 2048 :=
  ⟨(.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.split (.box (-11) 17 8192) (.box (-11) 19 8192) (.split (.box (-19) 33 16384) (.box (-19) 35 16384) (.box (-17) 33 16384) (.box (-17) 35 16384)) (.box (-9) 19 8192)) (.box (-5) 11 4096)),by decide +kernel⟩

private theorem cover08p184 : Certified face08.2 face08.1 (-3) 7 2048 :=
  ⟨(.box (-3) 7 2048),by decide +kernel⟩

private theorem cover08p186 : Certified face08.2 face08.1 (-3) 9 4096 :=
  ⟨(.split (.split (.split (.box (-31) 65 32768) (.box (-31) 67 32768) (.box (-29) 65 32768) (.box (-29) 67 32768)) (.box (-15) 35 16384) (.box (-13) 33 16384) (.box (-13) 35 16384)) (.split (.box (-15) 37 16384) (.box (-15) 39 16384) (.box (-13) 37 16384) (.box (-13) 39 16384)) (.box (-5) 17 8192) (.split (.box (-11) 37 16384) (.box (-11) 39 16384) (.box (-9) 37 16384) (.box (-9) 39 16384))),by decide +kernel⟩

private theorem cover08p187 : Certified face08.2 face08.1 (-3) 11 4096 :=
  ⟨(.split (.split (.box (-15) 41 16384) (.box (-15) 43 16384) (.box (-13) 41 16384) (.box (-13) 43 16384)) (.box (-7) 23 8192) (.split (.box (-11) 41 16384) (.box (-11) 43 16384) (.box (-9) 41 16384) (.box (-9) 43 16384)) (.split (.box (-11) 45 16384) (.box (-11) 47 16384) (.box (-9) 45 16384) (.box (-9) 47 16384))),by decide +kernel⟩

private theorem cover08p188 : Certified face08.2 face08.1 (-1) 9 4096 :=
  ⟨(.split (.box (-3) 17 8192) (.box (-3) 19 8192) (.box (-1) 17 8192) (.box (-1) 19 8192)),by decide +kernel⟩

private theorem cover08p189 : Certified face08.2 face08.1 (-1) 11 4096 :=
  ⟨(.split (.box (-3) 21 8192) (.split (.box (-7) 45 16384) (.box (-7) 47 16384) (.box (-5) 45 16384) (.box (-5) 47 16384)) (.box (-1) 21 8192) (.box (-1) 23 8192)),by decide +kernel⟩

private theorem cover08d185 : Certified face08.2 face08.1 (-1) 5 2048 :=
  merge (-1) 5 2048 cover08p186 cover08p187 cover08p188 cover08p189

private theorem cover08p191 : Certified face08.2 face08.1 (-3) 13 4096 :=
  ⟨(.split (.box (-7) 25 8192) (.box (-7) 27 8192) (.split (.box (-11) 49 16384) (.box (-11) 51 16384) (.box (-9) 49 16384) (.box (-9) 51 16384)) (.box (-5) 27 8192)),by decide +kernel⟩

private theorem cover08p192 : Certified face08.2 face08.1 (-3) 15 4096 :=
  ⟨(.box (-3) 15 4096),by decide +kernel⟩

private theorem cover08p193 : Certified face08.2 face08.1 (-1) 13 4096 :=
  ⟨(.split (.split (.box (-7) 49 16384) (.box (-7) 51 16384) (.box (-5) 49 16384) (.box (-5) 51 16384)) (.split (.box (-7) 53 16384) (.box (-7) 55 16384) (.box (-5) 53 16384) (.box (-5) 55 16384)) (.box (-1) 25 8192) (.split (.box (-3) 53 16384) (.box (-3) 55 16384) (.box (-1) 53 16384) (.box (-1) 55 16384))),by decide +kernel⟩

private theorem cover08p194 : Certified face08.2 face08.1 (-1) 15 4096 :=
  ⟨(.split (.split (.box (-7) 57 16384) (.box (-7) 59 16384) (.box (-5) 57 16384) (.box (-5) 59 16384)) (.split (.box (-7) 61 16384) (.box (-7) 63 16384) (.box (-5) 61 16384) (.box (-5) 63 16384)) (.split (.box (-3) 57 16384) (.box (-3) 59 16384) (.box (-1) 57 16384) (.box (-1) 59 16384)) (.split (.box (-3) 61 16384) (.split (.box (-7) 125 32768) (.box (-7) 127 32768) (.box (-5) 125 32768) (.box (-5) 127 32768)) (.box (-1) 61 16384) (.split (.box (-3) 125 32768) (.box (-3) 127 32768) (.box (-1) 125 32768) (.box (-1) 127 32768)))),by decide +kernel⟩

private theorem cover08d190 : Certified face08.2 face08.1 (-1) 7 2048 :=
  merge (-1) 7 2048 cover08p191 cover08p192 cover08p193 cover08p194

private theorem cover08d182 : Certified face08.2 face08.1 (-1) 3 1024 :=
  merge (-1) 3 1024 cover08p183 cover08p184 cover08d185 cover08d190

private theorem cover08d146 : Certified face08.2 face08.1 (-1) 1 512 :=
  merge (-1) 1 512 cover08p147 cover08p148 cover08d149 cover08d182

private theorem cover08p196 : Certified face08.2 face08.1 (-3) 5 1024 :=
  ⟨(.box (-3) 5 1024),by decide +kernel⟩

private theorem cover08p197 : Certified face08.2 face08.1 (-3) 7 1024 :=
  ⟨(.box (-3) 7 1024),by decide +kernel⟩

private theorem cover08p199 : Certified face08.2 face08.1 (-3) 9 2048 :=
  ⟨(.box (-3) 9 2048),by decide +kernel⟩

private theorem cover08p200 : Certified face08.2 face08.1 (-3) 11 2048 :=
  ⟨(.box (-3) 11 2048),by decide +kernel⟩

private theorem cover08p202 : Certified face08.2 face08.1 (-3) 17 4096 :=
  ⟨(.box (-3) 17 4096),by decide +kernel⟩

private theorem cover08p203 : Certified face08.2 face08.1 (-3) 19 4096 :=
  ⟨(.box (-3) 19 4096),by decide +kernel⟩

private theorem cover08p204 : Certified face08.2 face08.1 (-1) 17 4096 :=
  ⟨(.split (.box (-3) 33 8192) (.box (-3) 35 8192) (.split (.split (.box (-7) 129 32768) (.box (-7) 131 32768) (.box (-5) 129 32768) (.box (-5) 131 32768)) (.box (-3) 67 16384) (.split (.box (-3) 129 32768) (.box (-3) 131 32768) (.box (-1) 129 32768) (.box (-1) 131 32768)) (.split (.box (-3) 133 32768) (.box (-3) 135 32768) (.box (-1) 133 32768) (.box (-1) 135 32768))) (.split (.box (-3) 69 16384) (.box (-3) 71 16384) (.split (.box (-3) 137 32768) (.box (-3) 139 32768) (.box (-1) 137 32768) (.box (-1) 139 32768)) (.split (.box (-3) 141 32768) (.box (-3) 143 32768) (.box (-1) 141 32768) (.box (-1) 143 32768)))),by decide +kernel⟩

private theorem cover08p205 : Certified face08.2 face08.1 (-1) 19 4096 :=
  ⟨(.split (.box (-3) 37 8192) (.box (-3) 39 8192) (.split (.box (-3) 73 16384) (.box (-3) 75 16384) (.box (-1) 73 16384) (.box (-1) 75 16384)) (.box (-1) 39 8192)),by decide +kernel⟩

private theorem cover08d201 : Certified face08.2 face08.1 (-1) 9 2048 :=
  merge (-1) 9 2048 cover08p202 cover08p203 cover08p204 cover08p205

private theorem cover08p206 : Certified face08.2 face08.1 (-1) 11 2048 :=
  ⟨(.split (.box (-3) 21 4096) (.box (-3) 23 4096) (.split (.box (-3) 41 8192) (.box (-3) 43 8192) (.box (-1) 41 8192) (.box (-1) 43 8192)) (.box (-1) 23 4096)),by decide +kernel⟩

private theorem cover08d198 : Certified face08.2 face08.1 (-1) 5 1024 :=
  merge (-1) 5 1024 cover08p199 cover08p200 cover08d201 cover08p206

private theorem cover08p207 : Certified face08.2 face08.1 (-1) 7 1024 :=
  ⟨(.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048)),by decide +kernel⟩

private theorem cover08d195 : Certified face08.2 face08.1 (-1) 3 512 :=
  merge (-1) 3 512 cover08p196 cover08p197 cover08d198 cover08p207

private theorem cover08d143 : Certified face08.2 face08.1 (-1) 1 256 :=
  merge (-1) 1 256 cover08p144 cover08p145 cover08d146 cover08d195

private theorem cover08p208 : Certified face08.2 face08.1 (-1) 3 256 :=
  ⟨(.split (.box (-3) 5 512) (.box (-3) 7 512) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.box (-1) 9 1024) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover08d140 : Certified face08.2 face08.1 (-1) 1 128 :=
  merge (-1) 1 128 cover08p141 cover08p142 cover08d143 cover08p208

private theorem cover08p210 : Certified face08.2 face08.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover08p211 : Certified face08.2 face08.1 (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem cover08p212 : Certified face08.2 face08.1 (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover08p213 : Certified face08.2 face08.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.split (.box (-3) 49 2048) (.box (-3) 51 2048) (.box (-1) 49 2048) (.box (-1) 51 2048)) (.split (.box (-3) 53 2048) (.box (-3) 55 2048) (.box (-1) 53 2048) (.box (-1) 55 2048))) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover08d209 : Certified face08.2 face08.1 (-1) 3 128 :=
  merge (-1) 3 128 cover08p210 cover08p211 cover08p212 cover08p213

private theorem cover08d117 : Certified face08.2 face08.1 (-1) 1 64 :=
  merge (-1) 1 64 cover08d118 cover08p139 cover08d140 cover08d209

private theorem cover08p214 : Certified face08.2 face08.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover08d110 : Certified face08.2 face08.1 (-1) 1 32 :=
  merge (-1) 1 32 cover08d111 cover08p116 cover08d117 cover08p214

private theorem cover08p215 : Certified face08.2 face08.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover08d107 : Certified face08.2 face08.1 (-1) 1 16 :=
  merge (-1) 1 16 cover08p108 cover08p109 cover08d110 cover08p215

private theorem cover08p216 : Certified face08.2 face08.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover08d104 : Certified face08.2 face08.1 (-1) 1 8 :=
  merge (-1) 1 8 cover08p105 cover08p106 cover08d107 cover08p216

private theorem cover08p217 : Certified face08.2 face08.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover08d101 : Certified face08.2 face08.1 (-1) 1 4 :=
  merge (-1) 1 4 cover08p102 cover08p103 cover08d104 cover08p217

private theorem cover08p218 : Certified face08.2 face08.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover08d98 : Certified face08.2 face08.1 (-1) 1 2 :=
  merge (-1) 1 2 cover08p99 cover08p100 cover08d101 cover08p218

private theorem cover08p220 : Certified face08.2 face08.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover08p222 : Certified face08.2 face08.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover08p224 : Certified face08.2 face08.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover08p226 : Certified face08.2 face08.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover08p227 : Certified face08.2 face08.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover08p228 : Certified face08.2 face08.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover08p229 : Certified face08.2 face08.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover08d225 : Certified face08.2 face08.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover08p226 cover08p227 cover08p228 cover08p229

private theorem cover08p230 : Certified face08.2 face08.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover08p231 : Certified face08.2 face08.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover08d223 : Certified face08.2 face08.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover08p224 cover08d225 cover08p230 cover08p231

private theorem cover08p232 : Certified face08.2 face08.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover08p233 : Certified face08.2 face08.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover08d221 : Certified face08.2 face08.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover08p222 cover08d223 cover08p232 cover08p233

private theorem cover08p234 : Certified face08.2 face08.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover08p235 : Certified face08.2 face08.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover08d219 : Certified face08.2 face08.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover08p220 cover08d221 cover08p234 cover08p235

private theorem cover08p244 : Certified face08.2 face08.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)) (.split (.box 1 13 4096) (.split (.box 1 29 8192) (.split (.box 1 61 16384) (.box 1 63 16384) (.box 3 61 16384) (.box 3 63 16384)) (.box 3 29 8192) (.box 3 31 8192)) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover08p248 : Certified face08.2 face08.1 1 17 4096 :=
  ⟨(.split (.split (.box 1 65 16384) (.box 1 67 16384) (.box 3 65 16384) (.box 3 67 16384)) (.split (.split (.box 1 137 32768) (.box 1 139 32768) (.box 3 137 32768) (.box 3 139 32768)) (.split (.box 1 141 32768) (.box 1 143 32768) (.box 3 141 32768) (.box 3 143 32768)) (.box 3 69 16384) (.box 3 71 16384)) (.box 3 33 8192) (.box 3 35 8192)),by decide +kernel⟩

private theorem cover08p250 : Certified face08.2 face08.1 1 37 8192 :=
  ⟨(.split (.split (.box 1 145 32768) (.box 1 147 32768) (.box 3 145 32768) (.box 3 147 32768)) (.split (.box 1 149 32768) (.box 1 151 32768) (.split (.box 5 297 65536) (.box 5 299 65536) (.box 7 297 65536) (.box 7 299 65536)) (.split (.box 5 301 65536) (.box 5 303 65536) (.box 7 301 65536) (.box 7 303 65536))) (.split (.box 5 145 32768) (.box 5 147 32768) (.box 7 145 32768) (.box 7 147 32768)) (.split (.box 5 149 32768) (.split (.box 9 301 65536) (.box 9 303 65536) (.box 11 301 65536) (.box 11 303 65536)) (.box 7 149 32768) (.box 7 151 32768))),by decide +kernel⟩

private theorem cover08p252 : Certified face08.2 face08.1 1 77 16384 :=
  ⟨(.split (.box 1 153 32768) (.box 1 155 32768) (.box 3 153 32768) (.box 3 155 32768)),by decide +kernel⟩

private theorem cover08p253 : Certified face08.2 face08.1 1 79 16384 :=
  ⟨(.split (.box 1 157 32768) (.box 1 159 32768) (.box 3 157 32768) (.box 3 159 32768)),by decide +kernel⟩

private theorem cover08p254 : Certified face08.2 face08.1 3 77 16384 :=
  ⟨(.split (.split (.box 9 305 65536) (.box 9 307 65536) (.box 11 305 65536) (.box 11 307 65536)) (.split (.box 9 309 65536) (.box 9 311 65536) (.box 11 309 65536) (.box 11 311 65536)) (.box 7 153 32768) (.split (.box 13 309 65536) (.box 13 311 65536) (.box 15 309 65536) (.box 15 311 65536))),by decide +kernel⟩

private theorem cover08p255 : Certified face08.2 face08.1 3 79 16384 :=
  ⟨(.split (.split (.box 9 313 65536) (.box 9 315 65536) (.box 11 313 65536) (.box 11 315 65536)) (.split (.box 9 317 65536) (.box 9 319 65536) (.box 11 317 65536) (.box 11 319 65536)) (.split (.box 13 313 65536) (.box 13 315 65536) (.box 15 313 65536) (.box 15 315 65536)) (.split (.box 13 317 65536) (.split (.box 25 637 131072) (.box 25 639 131072) (.box 27 637 131072) (.box 27 639 131072)) (.box 15 317 65536) (.split (.box 29 637 131072) (.box 29 639 131072) (.box 31 637 131072) (.box 31 639 131072)))),by decide +kernel⟩

private theorem cover08d251 : Certified face08.2 face08.1 1 39 8192 :=
  merge 1 39 8192 cover08p252 cover08p253 cover08p254 cover08p255

private theorem cover08p256 : Certified face08.2 face08.1 3 37 8192 :=
  ⟨(.split (.box 5 73 16384) (.box 5 75 16384) (.box 7 73 16384) (.box 7 75 16384)),by decide +kernel⟩

private theorem cover08p257 : Certified face08.2 face08.1 3 39 8192 :=
  ⟨(.split (.split (.box 9 153 32768) (.box 9 155 32768) (.box 11 153 32768) (.box 11 155 32768)) (.split (.box 9 157 32768) (.split (.box 17 317 65536) (.box 17 319 65536) (.box 19 317 65536) (.box 19 319 65536)) (.box 11 157 32768) (.box 11 159 32768)) (.box 7 77 16384) (.box 7 79 16384)),by decide +kernel⟩

private theorem cover08d249 : Certified face08.2 face08.1 1 19 4096 :=
  merge 1 19 4096 cover08p250 cover08d251 cover08p256 cover08p257

private theorem cover08p258 : Certified face08.2 face08.1 3 17 4096 :=
  ⟨(.box 3 17 4096),by decide +kernel⟩

private theorem cover08p259 : Certified face08.2 face08.1 3 19 4096 :=
  ⟨(.split (.box 5 37 8192) (.box 5 39 8192) (.box 7 37 8192) (.box 7 39 8192)),by decide +kernel⟩

private theorem cover08d247 : Certified face08.2 face08.1 1 9 2048 :=
  merge 1 9 2048 cover08p248 cover08d249 cover08p258 cover08p259

private theorem cover08p263 : Certified face08.2 face08.1 1 81 16384 :=
  ⟨(.box 1 81 16384),by decide +kernel⟩

private theorem cover08p264 : Certified face08.2 face08.1 1 83 16384 :=
  ⟨(.box 1 83 16384),by decide +kernel⟩

private theorem cover08p265 : Certified face08.2 face08.1 3 81 16384 :=
  ⟨(.split (.box 5 161 32768) (.box 5 163 32768) (.split (.split (.box 25 641 131072) (.box 25 643 131072) (.box 27 641 131072) (.box 27 643 131072)) (.box 13 323 65536) (.split (.box 29 641 131072) (.box 29 643 131072) (.box 31 641 131072) (.box 31 643 131072)) (.split (.box 29 645 131072) (.box 29 647 131072) (.box 31 645 131072) (.box 31 647 131072))) (.split (.box 13 325 65536) (.box 13 327 65536) (.split (.box 29 649 131072) (.box 29 651 131072) (.box 31 649 131072) (.box 31 651 131072)) (.split (.box 29 653 131072) (.box 29 655 131072) (.box 31 653 131072) (.box 31 655 131072)))),by decide +kernel⟩

private theorem cover08p266 : Certified face08.2 face08.1 3 83 16384 :=
  ⟨(.split (.box 5 165 32768) (.box 5 167 32768) (.split (.box 13 329 65536) (.box 13 331 65536) (.split (.box 29 657 131072) (.box 29 659 131072) (.box 31 657 131072) (.box 31 659 131072)) (.box 15 331 65536)) (.split (.box 13 333 65536) (.box 13 335 65536) (.box 15 333 65536) (.box 15 335 65536))),by decide +kernel⟩

private theorem cover08d262 : Certified face08.2 face08.1 1 41 8192 :=
  merge 1 41 8192 cover08p263 cover08p264 cover08p265 cover08p266

private theorem cover08p267 : Certified face08.2 face08.1 1 43 8192 :=
  ⟨(.split (.box 1 85 16384) (.box 1 87 16384) (.split (.box 5 169 32768) (.box 5 171 32768) (.box 7 169 32768) (.box 7 171 32768)) (.box 3 87 16384)),by decide +kernel⟩

private theorem cover08p269 : Certified face08.2 face08.1 5 81 16384 :=
  ⟨(.split (.split (.box 17 321 65536) (.split (.box 33 645 131072) (.box 33 647 131072) (.box 35 645 131072) (.box 35 647 131072)) (.box 19 321 65536) (.box 19 323 65536)) (.split (.split (.box 33 649 131072) (.box 33 651 131072) (.box 35 649 131072) (.box 35 651 131072)) (.split (.box 33 653 131072) (.box 33 655 131072) (.box 35 653 131072) (.box 35 655 131072)) (.box 19 325 65536) (.box 19 327 65536)) (.box 11 161 32768) (.box 11 163 32768)),by decide +kernel⟩

private theorem cover08p272 : Certified face08.2 face08.1 17 329 65536 :=
  ⟨(.split (.split (.box 65 1313 262144) (.box 65 1315 262144) (.box 67 1313 262144) (.box 67 1315 262144)) (.split (.box 65 1317 262144) (.box 65 1319 262144) (.box 67 1317 262144) (.box 67 1319 262144)) (.box 35 657 131072) (.split (.box 69 1317 262144) (.box 69 1319 262144) (.box 71 1317 262144) (.box 71 1319 262144))),by decide +kernel⟩

private theorem cover08p273 : Certified face08.2 face08.1 17 331 65536 :=
  ⟨(.split (.box 33 661 131072) (.box 33 663 131072) (.split (.box 69 1321 262144) (.box 69 1323 262144) (.box 71 1321 262144) (.box 71 1323 262144)) (.split (.box 69 1325 262144) (.box 69 1327 262144) (.box 71 1325 262144) (.box 71 1327 262144))),by decide +kernel⟩

private theorem cover08p274 : Certified face08.2 face08.1 19 329 65536 :=
  ⟨(.split (.box 37 657 131072) (.box 37 659 131072) (.box 39 657 131072) (.box 39 659 131072)),by decide +kernel⟩

private theorem cover08p275 : Certified face08.2 face08.1 19 331 65536 :=
  ⟨(.split (.box 37 661 131072) (.split (.box 73 1325 262144) (.box 73 1327 262144) (.box 75 1325 262144) (.box 75 1327 262144)) (.box 39 661 131072) (.box 39 663 131072)),by decide +kernel⟩

private theorem cover08d271 : Certified face08.2 face08.1 9 165 32768 :=
  merge 9 165 32768 cover08p272 cover08p273 cover08p274 cover08p275

private theorem cover08p277 : Certified face08.2 face08.1 17 333 65536 :=
  ⟨(.split (.box 33 665 131072) (.box 33 667 131072) (.split (.box 69 1329 262144) (.box 69 1331 262144) (.box 71 1329 262144) (.box 71 1331 262144)) (.split (.box 69 1333 262144) (.box 69 1335 262144) (.box 71 1333 262144) (.box 71 1335 262144))),by decide +kernel⟩

private theorem cover08p278 : Certified face08.2 face08.1 17 335 65536 :=
  ⟨(.split (.box 33 669 131072) (.box 33 671 131072) (.box 35 669 131072) (.box 35 671 131072)),by decide +kernel⟩

private theorem cover08p279 : Certified face08.2 face08.1 19 333 65536 :=
  ⟨(.split (.split (.box 73 1329 262144) (.box 73 1331 262144) (.box 75 1329 262144) (.box 75 1331 262144)) (.split (.box 73 1333 262144) (.box 73 1335 262144) (.box 75 1333 262144) (.box 75 1335 262144)) (.box 39 665 131072) (.box 39 667 131072)),by decide +kernel⟩

private theorem cover08p280 : Certified face08.2 face08.1 19 335 65536 :=
  ⟨(.split (.split (.box 73 1337 262144) (.box 73 1339 262144) (.box 75 1337 262144) (.box 75 1339 262144)) (.split (.box 73 1341 262144) (.box 73 1343 262144) (.box 75 1341 262144) (.box 75 1343 262144)) (.split (.box 77 1337 262144) (.box 77 1339 262144) (.box 79 1337 262144) (.box 79 1339 262144)) (.split (.box 77 1341 262144) (.box 77 1343 262144) (.box 79 1341 262144) (.box 79 1343 262144))),by decide +kernel⟩

private theorem cover08d276 : Certified face08.2 face08.1 9 167 32768 :=
  merge 9 167 32768 cover08p277 cover08p278 cover08p279 cover08p280

private theorem cover08p281 : Certified face08.2 face08.1 11 165 32768 :=
  ⟨(.split (.box 21 329 65536) (.box 21 331 65536) (.box 23 329 65536) (.box 23 331 65536)),by decide +kernel⟩

private theorem cover08p282 : Certified face08.2 face08.1 11 167 32768 :=
  ⟨(.split (.box 21 333 65536) (.split (.box 41 669 131072) (.box 41 671 131072) (.box 43 669 131072) (.box 43 671 131072)) (.box 23 333 65536) (.box 23 335 65536)),by decide +kernel⟩

private theorem cover08d270 : Certified face08.2 face08.1 5 83 16384 :=
  merge 5 83 16384 cover08d271 cover08d276 cover08p281 cover08p282

private theorem cover08p283 : Certified face08.2 face08.1 7 81 16384 :=
  ⟨(.box 7 81 16384),by decide +kernel⟩

private theorem cover08p284 : Certified face08.2 face08.1 7 83 16384 :=
  ⟨(.split (.box 13 165 32768) (.box 13 167 32768) (.box 15 165 32768) (.box 15 167 32768)),by decide +kernel⟩

private theorem cover08d268 : Certified face08.2 face08.1 3 41 8192 :=
  merge 3 41 8192 cover08p269 cover08d270 cover08p283 cover08p284

private theorem cover08p287 : Certified face08.2 face08.1 9 169 32768 :=
  ⟨(.split (.box 17 337 65536) (.box 17 339 65536) (.split (.split (.box 73 1345 262144) (.box 73 1347 262144) (.box 75 1345 262144) (.box 75 1347 262144)) (.box 37 675 131072) (.split (.box 77 1345 262144) (.box 77 1347 262144) (.box 79 1345 262144) (.box 79 1347 262144)) (.split (.box 77 1349 262144) (.box 77 1351 262144) (.box 79 1349 262144) (.box 79 1351 262144))) (.split (.box 37 677 131072) (.box 37 679 131072) (.split (.box 77 1353 262144) (.box 77 1355 262144) (.box 79 1353 262144) (.box 79 1355 262144)) (.split (.box 77 1357 262144) (.box 77 1359 262144) (.box 79 1357 262144) (.box 79 1359 262144)))),by decide +kernel⟩

private theorem cover08p288 : Certified face08.2 face08.1 9 171 32768 :=
  ⟨(.split (.box 17 341 65536) (.box 17 343 65536) (.split (.box 37 681 131072) (.box 37 683 131072) (.box 39 681 131072) (.box 39 683 131072)) (.box 19 343 65536)),by decide +kernel⟩

private theorem cover08p289 : Certified face08.2 face08.1 11 169 32768 :=
  ⟨(.split (.split (.box 41 673 131072) (.split (.box 81 1349 262144) (.box 81 1351 262144) (.box 83 1349 262144) (.box 83 1351 262144)) (.box 43 673 131072) (.box 43 675 131072)) (.split (.split (.box 81 1353 262144) (.box 81 1355 262144) (.box 83 1353 262144) (.box 83 1355 262144)) (.split (.box 81 1357 262144) (.box 81 1359 262144) (.box 83 1357 262144) (.box 83 1359 262144)) (.box 43 677 131072) (.box 43 679 131072)) (.box 23 337 65536) (.box 23 339 65536)),by decide +kernel⟩

private theorem cover08p290 : Certified face08.2 face08.1 11 171 32768 :=
  ⟨(.split (.split (.split (.box 81 1361 262144) (.box 81 1363 262144) (.box 83 1361 262144) (.box 83 1363 262144)) (.split (.box 81 1365 262144) (.box 81 1367 262144) (.box 83 1365 262144) (.box 83 1367 262144)) (.box 43 681 131072) (.split (.box 85 1365 262144) (.box 85 1367 262144) (.box 87 1365 262144) (.box 87 1367 262144))) (.split (.box 41 685 131072) (.box 41 687 131072) (.split (.box 85 1369 262144) (.box 85 1371 262144) (.box 87 1369 262144) (.box 87 1371 262144)) (.box 43 687 131072)) (.split (.box 45 681 131072) (.box 45 683 131072) (.box 47 681 131072) (.box 47 683 131072)) (.split (.box 45 685 131072) (.box 45 687 131072) (.box 47 685 131072) (.box 47 687 131072))),by decide +kernel⟩

private theorem cover08d286 : Certified face08.2 face08.1 5 85 16384 :=
  merge 5 85 16384 cover08p287 cover08p288 cover08p289 cover08p290

private theorem cover08p291 : Certified face08.2 face08.1 5 87 16384 :=
  ⟨(.split (.split (.box 17 345 65536) (.box 17 347 65536) (.box 19 345 65536) (.box 19 347 65536)) (.box 9 175 32768) (.split (.split (.box 41 689 131072) (.box 41 691 131072) (.box 43 689 131072) (.box 43 691 131072)) (.split (.box 41 693 131072) (.box 41 695 131072) (.box 43 693 131072) (.box 43 695 131072)) (.split (.box 45 689 131072) (.box 45 691 131072) (.box 47 689 131072) (.box 47 691 131072)) (.split (.box 45 693 131072) (.box 45 695 131072) (.box 47 693 131072) (.box 47 695 131072))) (.split (.box 21 349 65536) (.box 21 351 65536) (.split (.box 45 697 131072) (.box 45 699 131072) (.box 47 697 131072) (.box 47 699 131072)) (.box 23 351 65536))),by decide +kernel⟩

private theorem cover08p292 : Certified face08.2 face08.1 7 85 16384 :=
  ⟨(.split (.box 13 169 32768) (.box 13 171 32768) (.box 15 169 32768) (.box 15 171 32768)),by decide +kernel⟩

private theorem cover08p293 : Certified face08.2 face08.1 7 87 16384 :=
  ⟨(.split (.split (.box 25 345 65536) (.box 25 347 65536) (.box 27 345 65536) (.box 27 347 65536)) (.split (.box 25 349 65536) (.split (.box 49 701 131072) (.box 49 703 131072) (.box 51 701 131072) (.box 51 703 131072)) (.box 27 349 65536) (.box 27 351 65536)) (.box 15 173 32768) (.box 15 175 32768)),by decide +kernel⟩

private theorem cover08d285 : Certified face08.2 face08.1 3 43 8192 :=
  merge 3 43 8192 cover08d286 cover08p291 cover08p292 cover08p293

private theorem cover08d261 : Certified face08.2 face08.1 1 21 4096 :=
  merge 1 21 4096 cover08d262 cover08p267 cover08d268 cover08d285

private theorem cover08p295 : Certified face08.2 face08.1 1 45 8192 :=
  ⟨(.split (.box 1 89 16384) (.box 1 91 16384) (.box 3 89 16384) (.box 3 91 16384)),by decide +kernel⟩

private theorem cover08p296 : Certified face08.2 face08.1 1 47 8192 :=
  ⟨(.box 1 47 8192),by decide +kernel⟩

private theorem cover08p298 : Certified face08.2 face08.1 5 89 16384 :=
  ⟨(.split (.box 9 177 32768) (.box 9 179 32768) (.split (.box 21 353 65536) (.box 21 355 65536) (.box 23 353 65536) (.box 23 355 65536)) (.split (.box 21 357 65536) (.box 21 359 65536) (.box 23 357 65536) (.box 23 359 65536))),by decide +kernel⟩

private theorem cover08p299 : Certified face08.2 face08.1 5 91 16384 :=
  ⟨(.split (.box 9 181 32768) (.box 9 183 32768) (.box 11 181 32768) (.box 11 183 32768)),by decide +kernel⟩

private theorem cover08p300 : Certified face08.2 face08.1 7 89 16384 :=
  ⟨(.split (.split (.split (.box 49 705 131072) (.box 49 707 131072) (.box 51 705 131072) (.box 51 707 131072)) (.box 25 355 65536) (.box 27 353 65536) (.box 27 355 65536)) (.split (.box 25 357 65536) (.box 25 359 65536) (.box 27 357 65536) (.box 27 359 65536)) (.box 15 177 32768) (.box 15 179 32768)),by decide +kernel⟩

private theorem cover08p301 : Certified face08.2 face08.1 7 91 16384 :=
  ⟨(.split (.split (.box 25 361 65536) (.box 25 363 65536) (.box 27 361 65536) (.box 27 363 65536)) (.split (.box 25 365 65536) (.box 25 367 65536) (.box 27 365 65536) (.box 27 367 65536)) (.split (.box 29 361 65536) (.box 29 363 65536) (.box 31 361 65536) (.box 31 363 65536)) (.split (.box 29 365 65536) (.box 29 367 65536) (.box 31 365 65536) (.box 31 367 65536))),by decide +kernel⟩

private theorem cover08d297 : Certified face08.2 face08.1 3 45 8192 :=
  merge 3 45 8192 cover08p298 cover08p299 cover08p300 cover08p301

private theorem cover08p302 : Certified face08.2 face08.1 3 47 8192 :=
  ⟨(.split (.box 5 93 16384) (.box 5 95 16384) (.split (.box 13 185 32768) (.box 13 187 32768) (.split (.box 29 369 65536) (.box 29 371 65536) (.box 31 369 65536) (.box 31 371 65536)) (.box 15 187 32768)) (.split (.box 13 189 32768) (.box 13 191 32768) (.box 15 189 32768) (.box 15 191 32768))),by decide +kernel⟩

private theorem cover08d294 : Certified face08.2 face08.1 1 23 4096 :=
  merge 1 23 4096 cover08p295 cover08p296 cover08d297 cover08p302

private theorem cover08p303 : Certified face08.2 face08.1 3 21 4096 :=
  ⟨(.split (.box 5 41 8192) (.split (.box 9 85 16384) (.box 9 87 16384) (.box 11 85 16384) (.box 11 87 16384)) (.box 7 41 8192) (.box 7 43 8192)),by decide +kernel⟩

private theorem cover08p304 : Certified face08.2 face08.1 3 23 4096 :=
  ⟨(.split (.split (.box 9 89 16384) (.split (.box 17 181 32768) (.box 17 183 32768) (.box 19 181 32768) (.box 19 183 32768)) (.box 11 89 16384) (.box 11 91 16384)) (.split (.split (.box 17 185 32768) (.box 17 187 32768) (.box 19 185 32768) (.box 19 187 32768)) (.split (.box 17 189 32768) (.box 17 191 32768) (.box 19 189 32768) (.box 19 191 32768)) (.box 11 93 16384) (.box 11 95 16384)) (.box 7 45 8192) (.box 7 47 8192)),by decide +kernel⟩

private theorem cover08d260 : Certified face08.2 face08.1 1 11 2048 :=
  merge 1 11 2048 cover08d261 cover08d294 cover08p303 cover08p304

private theorem cover08p305 : Certified face08.2 face08.1 3 9 2048 :=
  ⟨(.split (.box 5 17 4096) (.box 5 19 4096) (.box 7 17 4096) (.box 7 19 4096)),by decide +kernel⟩

private theorem cover08p306 : Certified face08.2 face08.1 3 11 2048 :=
  ⟨(.split (.box 5 21 4096) (.box 5 23 4096) (.box 7 21 4096) (.box 7 23 4096)),by decide +kernel⟩

private theorem cover08d246 : Certified face08.2 face08.1 1 5 1024 :=
  merge 1 5 1024 cover08d247 cover08d260 cover08p305 cover08p306

private theorem cover08p309 : Certified face08.2 face08.1 1 25 4096 :=
  ⟨(.split (.box 1 49 8192) (.box 1 51 8192) (.split (.box 5 97 16384) (.box 5 99 16384) (.split (.box 13 193 32768) (.box 13 195 32768) (.box 15 193 32768) (.box 15 195 32768)) (.box 7 99 16384)) (.split (.box 5 101 16384) (.box 5 103 16384) (.box 7 101 16384) (.box 7 103 16384))),by decide +kernel⟩

private theorem cover08p310 : Certified face08.2 face08.1 1 27 4096 :=
  ⟨(.split (.box 1 53 8192) (.box 1 55 8192) (.box 3 53 8192) (.box 3 55 8192)),by decide +kernel⟩

private theorem cover08p311 : Certified face08.2 face08.1 3 25 4096 :=
  ⟨(.split (.split (.split (.box 17 193 32768) (.box 17 195 32768) (.box 19 193 32768) (.box 19 195 32768)) (.split (.box 17 197 32768) (.box 17 199 32768) (.box 19 197 32768) (.box 19 199 32768)) (.box 11 97 16384) (.box 11 99 16384)) (.split (.box 9 101 16384) (.box 9 103 16384) (.box 11 101 16384) (.box 11 103 16384)) (.box 7 49 8192) (.split (.box 13 101 16384) (.box 13 103 16384) (.box 15 101 16384) (.box 15 103 16384))),by decide +kernel⟩

private theorem cover08p312 : Certified face08.2 face08.1 3 27 4096 :=
  ⟨(.split (.split (.box 9 105 16384) (.box 9 107 16384) (.box 11 105 16384) (.box 11 107 16384)) (.split (.box 9 109 16384) (.box 9 111 16384) (.box 11 109 16384) (.box 11 111 16384)) (.split (.box 13 105 16384) (.box 13 107 16384) (.box 15 105 16384) (.box 15 107 16384)) (.split (.box 13 109 16384) (.box 13 111 16384) (.box 15 109 16384) (.box 15 111 16384))),by decide +kernel⟩

private theorem cover08d308 : Certified face08.2 face08.1 1 13 2048 :=
  merge 1 13 2048 cover08p309 cover08p310 cover08p311 cover08p312

private theorem cover08p313 : Certified face08.2 face08.1 1 15 2048 :=
  ⟨(.split (.box 1 29 4096) (.box 1 31 4096) (.split (.box 5 57 8192) (.box 5 59 8192) (.split (.box 13 113 16384) (.box 13 115 16384) (.box 15 113 16384) (.box 15 115 16384)) (.box 7 59 8192)) (.split (.box 5 61 8192) (.box 5 63 8192) (.box 7 61 8192) (.box 7 63 8192))),by decide +kernel⟩

private theorem cover08p314 : Certified face08.2 face08.1 3 13 2048 :=
  ⟨(.split (.split (.box 9 49 8192) (.box 9 51 8192) (.box 11 49 8192) (.box 11 51 8192)) (.split (.box 9 53 8192) (.box 9 55 8192) (.box 11 53 8192) (.box 11 55 8192)) (.box 7 25 4096) (.box 7 27 4096)),by decide +kernel⟩

private theorem cover08p315 : Certified face08.2 face08.1 3 15 2048 :=
  ⟨(.split (.split (.box 9 57 8192) (.box 9 59 8192) (.box 11 57 8192) (.box 11 59 8192)) (.split (.box 9 61 8192) (.box 9 63 8192) (.box 11 61 8192) (.box 11 63 8192)) (.box 7 29 4096) (.box 7 31 4096)),by decide +kernel⟩

private theorem cover08d307 : Certified face08.2 face08.1 1 7 1024 :=
  merge 1 7 1024 cover08d308 cover08p313 cover08p314 cover08p315

private theorem cover08p316 : Certified face08.2 face08.1 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem cover08p317 : Certified face08.2 face08.1 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.split (.box 9 29 4096) (.box 9 31 4096) (.box 11 29 4096) (.box 11 31 4096)) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem cover08d245 : Certified face08.2 face08.1 1 3 512 :=
  merge 1 3 512 cover08d246 cover08d307 cover08p316 cover08p317

private theorem cover08p318 : Certified face08.2 face08.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover08p319 : Certified face08.2 face08.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover08d243 : Certified face08.2 face08.1 1 1 256 :=
  merge 1 1 256 cover08p244 cover08d245 cover08p318 cover08p319

private theorem cover08p322 : Certified face08.2 face08.1 1 9 1024 :=
  ⟨(.split (.split (.box 1 33 4096) (.box 1 35 4096) (.split (.box 5 65 8192) (.box 5 67 8192) (.box 7 65 8192) (.box 7 67 8192)) (.box 3 35 4096)) (.split (.box 1 37 4096) (.box 1 39 4096) (.box 3 37 4096) (.box 3 39 4096)) (.split (.split (.box 9 65 8192) (.box 9 67 8192) (.box 11 65 8192) (.box 11 67 8192)) (.split (.box 9 69 8192) (.box 9 71 8192) (.box 11 69 8192) (.box 11 71 8192)) (.box 7 33 4096) (.box 7 35 4096)) (.split (.split (.box 9 73 8192) (.box 9 75 8192) (.box 11 73 8192) (.box 11 75 8192)) (.box 5 39 4096) (.box 7 37 4096) (.box 7 39 4096))),by decide +kernel⟩

private theorem cover08p323 : Certified face08.2 face08.1 1 11 1024 :=
  ⟨(.split (.split (.box 1 41 4096) (.box 1 43 4096) (.box 3 41 4096) (.box 3 43 4096)) (.box 1 23 2048) (.split (.box 5 41 4096) (.box 5 43 4096) (.box 7 41 4096) (.box 7 43 4096)) (.split (.box 5 45 4096) (.box 5 47 4096) (.box 7 45 4096) (.box 7 47 4096))),by decide +kernel⟩

private theorem cover08p324 : Certified face08.2 face08.1 3 9 1024 :=
  ⟨(.split (.split (.box 9 33 4096) (.box 9 35 4096) (.box 11 33 4096) (.box 11 35 4096)) (.split (.box 9 37 4096) (.box 9 39 4096) (.box 11 37 4096) (.box 11 39 4096)) (.box 7 17 2048) (.box 7 19 2048)),by decide +kernel⟩

private theorem cover08p325 : Certified face08.2 face08.1 3 11 1024 :=
  ⟨(.split (.split (.box 9 41 4096) (.box 9 43 4096) (.box 11 41 4096) (.box 11 43 4096)) (.split (.box 9 45 4096) (.box 9 47 4096) (.box 11 45 4096) (.box 11 47 4096)) (.box 7 21 2048) (.box 7 23 2048)),by decide +kernel⟩

private theorem cover08d321 : Certified face08.2 face08.1 1 5 512 :=
  merge 1 5 512 cover08p322 cover08p323 cover08p324 cover08p325

private theorem cover08p327 : Certified face08.2 face08.1 1 13 1024 :=
  ⟨(.split (.box 1 25 2048) (.box 1 27 2048) (.split (.box 5 49 4096) (.box 5 51 4096) (.box 7 49 4096) (.box 7 51 4096)) (.split (.box 5 53 4096) (.box 5 55 4096) (.box 7 53 4096) (.box 7 55 4096))),by decide +kernel⟩

private theorem cover08p328 : Certified face08.2 face08.1 1 15 1024 :=
  ⟨(.split (.box 1 29 2048) (.box 1 31 2048) (.split (.box 5 57 4096) (.box 5 59 4096) (.box 7 57 4096) (.box 7 59 4096)) (.split (.box 5 61 4096) (.box 5 63 4096) (.box 7 61 4096) (.box 7 63 4096))),by decide +kernel⟩

private theorem cover08p329 : Certified face08.2 face08.1 3 13 1024 :=
  ⟨(.split (.split (.box 9 49 4096) (.box 9 51 4096) (.box 11 49 4096) (.box 11 51 4096)) (.split (.box 9 53 4096) (.box 9 55 4096) (.box 11 53 4096) (.box 11 55 4096)) (.box 7 25 2048) (.box 7 27 2048)),by decide +kernel⟩

private theorem cover08p330 : Certified face08.2 face08.1 3 15 1024 :=
  ⟨(.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048)),by decide +kernel⟩

private theorem cover08d326 : Certified face08.2 face08.1 1 7 512 :=
  merge 1 7 512 cover08p327 cover08p328 cover08p329 cover08p330

private theorem cover08p331 : Certified face08.2 face08.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover08p332 : Certified face08.2 face08.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover08d320 : Certified face08.2 face08.1 1 3 256 :=
  merge 1 3 256 cover08d321 cover08d326 cover08p331 cover08p332

private theorem cover08p333 : Certified face08.2 face08.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover08p334 : Certified face08.2 face08.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover08d242 : Certified face08.2 face08.1 1 1 128 :=
  merge 1 1 128 cover08d243 cover08d320 cover08p333 cover08p334

private theorem cover08p337 : Certified face08.2 face08.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.split (.box 5 65 4096) (.box 5 67 4096) (.box 7 65 4096) (.box 7 67 4096)) (.split (.box 5 69 4096) (.box 5 71 4096) (.box 7 69 4096) (.box 7 71 4096))) (.split (.box 1 37 2048) (.box 1 39 2048) (.split (.box 5 73 4096) (.box 5 75 4096) (.box 7 73 4096) (.box 7 75 4096)) (.split (.box 5 77 4096) (.box 5 79 4096) (.box 7 77 4096) (.box 7 79 4096))) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover08p338 : Certified face08.2 face08.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.split (.box 5 81 4096) (.box 5 83 4096) (.box 7 81 4096) (.box 7 83 4096)) (.split (.box 5 85 4096) (.box 5 87 4096) (.box 7 85 4096) (.box 7 87 4096))) (.split (.box 1 45 2048) (.box 1 47 2048) (.split (.box 5 89 4096) (.box 5 91 4096) (.box 7 89 4096) (.box 7 91 4096)) (.split (.box 5 93 4096) (.box 5 95 4096) (.box 7 93 4096) (.box 7 95 4096))) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover08p339 : Certified face08.2 face08.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover08p340 : Certified face08.2 face08.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.split (.box 9 45 2048) (.box 9 47 2048) (.box 11 45 2048) (.box 11 47 2048)) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover08d336 : Certified face08.2 face08.1 1 5 256 :=
  merge 1 5 256 cover08p337 cover08p338 cover08p339 cover08p340

private theorem cover08p342 : Certified face08.2 face08.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover08p343 : Certified face08.2 face08.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover08p344 : Certified face08.2 face08.1 3 13 512 :=
  ⟨(.split (.split (.box 9 49 2048) (.box 9 51 2048) (.box 11 49 2048) (.box 11 51 2048)) (.split (.box 9 53 2048) (.box 9 55 2048) (.box 11 53 2048) (.box 11 55 2048)) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover08p345 : Certified face08.2 face08.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover08d341 : Certified face08.2 face08.1 1 7 256 :=
  merge 1 7 256 cover08p342 cover08p343 cover08p344 cover08p345

private theorem cover08p346 : Certified face08.2 face08.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover08p347 : Certified face08.2 face08.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover08d335 : Certified face08.2 face08.1 1 3 128 :=
  merge 1 3 128 cover08d336 cover08d341 cover08p346 cover08p347

private theorem cover08p348 : Certified face08.2 face08.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover08p349 : Certified face08.2 face08.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover08d241 : Certified face08.2 face08.1 1 1 64 :=
  merge 1 1 64 cover08d242 cover08d335 cover08p348 cover08p349

private theorem cover08p350 : Certified face08.2 face08.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.split (.box 5 33 1024) (.box 5 35 1024) (.box 7 33 1024) (.box 7 35 1024)) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover08p351 : Certified face08.2 face08.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover08p352 : Certified face08.2 face08.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover08d240 : Certified face08.2 face08.1 1 1 32 :=
  merge 1 1 32 cover08d241 cover08p350 cover08p351 cover08p352

private theorem cover08p353 : Certified face08.2 face08.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover08p354 : Certified face08.2 face08.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover08p355 : Certified face08.2 face08.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover08d239 : Certified face08.2 face08.1 1 1 16 :=
  merge 1 1 16 cover08d240 cover08p353 cover08p354 cover08p355

private theorem cover08p356 : Certified face08.2 face08.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover08p357 : Certified face08.2 face08.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover08p358 : Certified face08.2 face08.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover08d238 : Certified face08.2 face08.1 1 1 8 :=
  merge 1 1 8 cover08d239 cover08p356 cover08p357 cover08p358

private theorem cover08p359 : Certified face08.2 face08.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover08p360 : Certified face08.2 face08.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover08p361 : Certified face08.2 face08.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover08d237 : Certified face08.2 face08.1 1 1 4 :=
  merge 1 1 4 cover08d238 cover08p359 cover08p360 cover08p361

private theorem cover08p362 : Certified face08.2 face08.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover08p363 : Certified face08.2 face08.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover08p364 : Certified face08.2 face08.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover08d236 : Certified face08.2 face08.1 1 1 2 :=
  merge 1 1 2 cover08d237 cover08p362 cover08p363 cover08p364

private theorem cover08d0 : Certified face08.2 face08.1 0 0 1 :=
  merge 0 0 1 cover08d1 cover08d98 cover08d219 cover08d236

theorem cover08 : Certified face08.2 face08.1 0 0 1 := cover08d0

end Page.Affine.Box
