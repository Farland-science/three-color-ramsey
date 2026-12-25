module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover19p2 : Certified face19.2 face19.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover19p3 : Certified face19.2 face19.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover19p4 : Certified face19.2 face19.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover19p6 : Certified face19.2 face19.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover19p7 : Certified face19.2 face19.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover19p8 : Certified face19.2 face19.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover19p10 : Certified face19.2 face19.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover19p12 : Certified face19.2 face19.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.box (-15) (-5) 64) (.box (-13) (-7) 64) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover19p13 : Certified face19.2 face19.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover19p14 : Certified face19.2 face19.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover19p16 : Certified face19.2 face19.1 (-11) (-3) 64 :=
  ⟨(.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)),by decide +kernel⟩

private theorem cover19p17 : Certified face19.2 face19.1 (-11) (-1) 64 :=
  ⟨(.split (.split (.box (-47) (-7) 256) (.box (-47) (-5) 256) (.box (-45) (-7) 256) (.box (-45) (-5) 256)) (.box (-23) (-1) 128) (.split (.box (-43) (-7) 256) (.box (-43) (-5) 256) (.box (-41) (-7) 256) (.box (-41) (-5) 256)) (.split (.box (-43) (-3) 256) (.box (-43) (-1) 256) (.box (-41) (-3) 256) (.box (-41) (-1) 256))),by decide +kernel⟩

private theorem cover19p18 : Certified face19.2 face19.1 (-9) (-3) 64 :=
  ⟨(.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))),by decide +kernel⟩

private theorem cover19p19 : Certified face19.2 face19.1 (-9) (-1) 64 :=
  ⟨(.split (.split (.box (-39) (-7) 256) (.box (-39) (-5) 256) (.box (-37) (-7) 256) (.box (-37) (-5) 256)) (.split (.box (-39) (-3) 256) (.box (-39) (-1) 256) (.box (-37) (-3) 256) (.box (-37) (-1) 256)) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.split (.box (-35) (-3) 256) (.box (-35) (-1) 256) (.box (-33) (-3) 256) (.box (-33) (-1) 256))),by decide +kernel⟩

private theorem cover19d15 : Certified face19.2 face19.1 (-5) (-1) 32 :=
  merge (-5) (-1) 32 cover19p16 cover19p17 cover19p18 cover19p19

private theorem cover19d11 : Certified face19.2 face19.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover19p12 cover19p13 cover19p14 cover19d15

private theorem cover19p20 : Certified face19.2 face19.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover19p22 : Certified face19.2 face19.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover19p24 : Certified face19.2 face19.1 (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.box (-13) (-7) 128) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover19p25 : Certified face19.2 face19.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.split (.box (-31) (-3) 256) (.box (-31) (-1) 256) (.split (.box (-59) (-7) 512) (.box (-59) (-5) 512) (.box (-57) (-7) 512) (.box (-57) (-5) 512)) (.box (-29) (-1) 256)) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.split (.box (-55) (-7) 512) (.box (-55) (-5) 512) (.box (-53) (-7) 512) (.box (-53) (-5) 512)) (.box (-27) (-1) 256) (.split (.box (-51) (-7) 512) (.box (-51) (-5) 512) (.box (-49) (-7) 512) (.box (-49) (-5) 512)) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover19p26 : Certified face19.2 face19.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover19p28 : Certified face19.2 face19.1 (-11) (-3) 128 :=
  ⟨(.split (.box (-23) (-7) 256) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.box (-21) (-7) 256) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover19p29 : Certified face19.2 face19.1 (-11) (-1) 128 :=
  ⟨(.split (.split (.box (-47) (-7) 512) (.box (-47) (-5) 512) (.box (-45) (-7) 512) (.box (-45) (-5) 512)) (.box (-23) (-1) 256) (.split (.box (-43) (-7) 512) (.box (-43) (-5) 512) (.box (-41) (-7) 512) (.box (-41) (-5) 512)) (.split (.box (-43) (-3) 512) (.box (-43) (-1) 512) (.box (-41) (-3) 512) (.box (-41) (-1) 512))),by decide +kernel⟩

private theorem cover19p30 : Certified face19.2 face19.1 (-9) (-3) 128 :=
  ⟨(.split (.box (-19) (-7) 256) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.box (-17) (-7) 256) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem cover19p31 : Certified face19.2 face19.1 (-9) (-1) 128 :=
  ⟨(.split (.split (.box (-39) (-7) 512) (.box (-39) (-5) 512) (.box (-37) (-7) 512) (.box (-37) (-5) 512)) (.split (.box (-39) (-3) 512) (.box (-39) (-1) 512) (.box (-37) (-3) 512) (.box (-37) (-1) 512)) (.split (.box (-35) (-7) 512) (.split (.box (-71) (-11) 1024) (.box (-71) (-9) 1024) (.box (-69) (-11) 1024) (.box (-69) (-9) 1024)) (.box (-33) (-7) 512) (.split (.box (-67) (-11) 1024) (.box (-67) (-9) 1024) (.box (-65) (-11) 1024) (.box (-65) (-9) 1024))) (.split (.split (.box (-71) (-7) 1024) (.box (-71) (-5) 1024) (.box (-69) (-7) 1024) (.box (-69) (-5) 1024)) (.box (-35) (-1) 512) (.split (.box (-67) (-7) 1024) (.box (-67) (-5) 1024) (.box (-65) (-7) 1024) (.box (-65) (-5) 1024)) (.box (-33) (-1) 512))),by decide +kernel⟩

private theorem cover19d27 : Certified face19.2 face19.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover19p28 cover19p29 cover19p30 cover19p31

private theorem cover19d23 : Certified face19.2 face19.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover19p24 cover19p25 cover19p26 cover19d27

private theorem cover19p32 : Certified face19.2 face19.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover19p34 : Certified face19.2 face19.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover19p36 : Certified face19.2 face19.1 (-7) (-3) 128 :=
  ⟨(.split (.box (-15) (-7) 256) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.box (-13) (-7) 256) (.split (.box (-27) (-11) 512) (.box (-27) (-9) 512) (.box (-25) (-11) 512) (.box (-25) (-9) 512))),by decide +kernel⟩

private theorem cover19p38 : Certified face19.2 face19.1 (-15) (-3) 256 :=
  ⟨(.split (.box (-31) (-7) 512) (.split (.box (-63) (-11) 1024) (.box (-63) (-9) 1024) (.box (-61) (-11) 1024) (.box (-61) (-9) 1024)) (.box (-29) (-7) 512) (.split (.box (-59) (-11) 1024) (.box (-59) (-9) 1024) (.box (-57) (-11) 1024) (.box (-57) (-9) 1024))),by decide +kernel⟩

private theorem cover19p39 : Certified face19.2 face19.1 (-15) (-1) 256 :=
  ⟨(.split (.split (.box (-63) (-7) 1024) (.box (-63) (-5) 1024) (.box (-61) (-7) 1024) (.box (-61) (-5) 1024)) (.split (.box (-63) (-3) 1024) (.box (-63) (-1) 1024) (.box (-61) (-3) 1024) (.box (-61) (-1) 1024)) (.split (.box (-59) (-7) 1024) (.box (-59) (-5) 1024) (.split (.box (-115) (-15) 2048) (.box (-115) (-13) 2048) (.box (-113) (-15) 2048) (.box (-113) (-13) 2048)) (.split (.box (-115) (-11) 2048) (.box (-115) (-9) 2048) (.box (-113) (-11) 2048) (.box (-113) (-9) 2048))) (.split (.box (-59) (-3) 1024) (.box (-59) (-1) 1024) (.box (-57) (-3) 1024) (.box (-57) (-1) 1024))),by decide +kernel⟩

private theorem cover19p40 : Certified face19.2 face19.1 (-13) (-3) 256 :=
  ⟨(.split (.box (-27) (-7) 512) (.split (.box (-55) (-11) 1024) (.box (-55) (-9) 1024) (.box (-53) (-11) 1024) (.box (-53) (-9) 1024)) (.box (-25) (-7) 512) (.split (.box (-51) (-11) 1024) (.box (-51) (-9) 1024) (.box (-49) (-11) 1024) (.box (-49) (-9) 1024))),by decide +kernel⟩

private theorem cover19p42 : Certified face19.2 face19.1 (-27) (-3) 512 :=
  ⟨(.split (.split (.box (-111) (-15) 2048) (.box (-111) (-13) 2048) (.box (-109) (-15) 2048) (.box (-109) (-13) 2048)) (.split (.box (-111) (-11) 2048) (.box (-111) (-9) 2048) (.box (-109) (-11) 2048) (.box (-109) (-9) 2048)) (.split (.box (-107) (-15) 2048) (.box (-107) (-13) 2048) (.box (-105) (-15) 2048) (.box (-105) (-13) 2048)) (.split (.split (.box (-215) (-23) 4096) (.box (-215) (-21) 4096) (.box (-213) (-23) 4096) (.box (-213) (-21) 4096)) (.box (-107) (-9) 2048) (.split (.box (-211) (-23) 4096) (.box (-211) (-21) 4096) (.box (-209) (-23) 4096) (.box (-209) (-21) 4096)) (.split (.box (-211) (-19) 4096) (.box (-211) (-17) 4096) (.box (-209) (-19) 4096) (.box (-209) (-17) 4096)))),by decide +kernel⟩

private theorem cover19p43 : Certified face19.2 face19.1 (-27) (-1) 512 :=
  ⟨(.split (.box (-55) (-3) 1024) (.box (-55) (-1) 1024) (.split (.box (-107) (-7) 2048) (.box (-107) (-5) 2048) (.box (-105) (-7) 2048) (.box (-105) (-5) 2048)) (.box (-53) (-1) 1024)),by decide +kernel⟩

private theorem cover19p45 : Certified face19.2 face19.1 (-51) (-7) 1024 :=
  ⟨(.split (.box (-103) (-15) 2048) (.box (-103) (-13) 2048) (.box (-101) (-15) 2048) (.box (-101) (-13) 2048)),by decide +kernel⟩

private theorem cover19p46 : Certified face19.2 face19.1 (-51) (-5) 1024 :=
  ⟨(.split (.split (.box (-207) (-23) 4096) (.box (-207) (-21) 4096) (.box (-205) (-23) 4096) (.box (-205) (-21) 4096)) (.split (.box (-207) (-19) 4096) (.box (-207) (-17) 4096) (.split (.box (-411) (-39) 8192) (.box (-411) (-37) 8192) (.box (-409) (-39) 8192) (.box (-409) (-37) 8192)) (.box (-205) (-17) 4096)) (.split (.box (-203) (-23) 4096) (.box (-203) (-21) 4096) (.box (-201) (-23) 4096) (.box (-201) (-21) 4096)) (.split (.split (.box (-407) (-39) 8192) (.box (-407) (-37) 8192) (.box (-405) (-39) 8192) (.box (-405) (-37) 8192)) (.split (.box (-407) (-35) 8192) (.box (-407) (-33) 8192) (.box (-405) (-35) 8192) (.box (-405) (-33) 8192)) (.split (.box (-403) (-39) 8192) (.box (-403) (-37) 8192) (.box (-401) (-39) 8192) (.box (-401) (-37) 8192)) (.split (.box (-403) (-35) 8192) (.box (-403) (-33) 8192) (.box (-401) (-35) 8192) (.box (-401) (-33) 8192)))),by decide +kernel⟩

private theorem cover19p47 : Certified face19.2 face19.1 (-49) (-7) 1024 :=
  ⟨(.split (.box (-99) (-15) 2048) (.box (-99) (-13) 2048) (.box (-97) (-15) 2048) (.box (-97) (-13) 2048)),by decide +kernel⟩

private theorem cover19p49 : Certified face19.2 face19.1 (-99) (-11) 2048 :=
  ⟨(.split (.box (-199) (-23) 4096) (.box (-199) (-21) 4096) (.box (-197) (-23) 4096) (.box (-197) (-21) 4096)),by decide +kernel⟩

private theorem cover19p50 : Certified face19.2 face19.1 (-99) (-9) 2048 :=
  ⟨(.split (.split (.box (-399) (-39) 8192) (.box (-399) (-37) 8192) (.box (-397) (-39) 8192) (.box (-397) (-37) 8192)) (.split (.box (-399) (-35) 8192) (.box (-399) (-33) 8192) (.box (-397) (-35) 8192) (.box (-397) (-33) 8192)) (.split (.box (-395) (-39) 8192) (.box (-395) (-37) 8192) (.box (-393) (-39) 8192) (.box (-393) (-37) 8192)) (.split (.box (-395) (-35) 8192) (.box (-395) (-33) 8192) (.box (-393) (-35) 8192) (.box (-393) (-33) 8192))),by decide +kernel⟩

private theorem cover19p51 : Certified face19.2 face19.1 (-97) (-11) 2048 :=
  ⟨(.split (.box (-195) (-23) 4096) (.box (-195) (-21) 4096) (.box (-193) (-23) 4096) (.box (-193) (-21) 4096)),by decide +kernel⟩

private theorem cover19p52 : Certified face19.2 face19.1 (-97) (-9) 2048 :=
  ⟨(.split (.split (.box (-391) (-39) 8192) (.box (-391) (-37) 8192) (.box (-389) (-39) 8192) (.box (-389) (-37) 8192)) (.split (.box (-391) (-35) 8192) (.box (-391) (-33) 8192) (.box (-389) (-35) 8192) (.box (-389) (-33) 8192)) (.split (.box (-387) (-39) 8192) (.box (-387) (-37) 8192) (.box (-385) (-39) 8192) (.box (-385) (-37) 8192)) (.box (-193) (-17) 4096)),by decide +kernel⟩

private theorem cover19d48 : Certified face19.2 face19.1 (-49) (-5) 1024 :=
  merge (-49) (-5) 1024 cover19p49 cover19p50 cover19p51 cover19p52

private theorem cover19d44 : Certified face19.2 face19.1 (-25) (-3) 512 :=
  merge (-25) (-3) 512 cover19p45 cover19p46 cover19p47 cover19d48

private theorem cover19p53 : Certified face19.2 face19.1 (-25) (-1) 512 :=
  ⟨(.split (.split (.box (-103) (-7) 2048) (.box (-103) (-5) 2048) (.box (-101) (-7) 2048) (.box (-101) (-5) 2048)) (.box (-51) (-1) 1024) (.split (.box (-99) (-7) 2048) (.box (-99) (-5) 2048) (.box (-97) (-7) 2048) (.box (-97) (-5) 2048)) (.box (-49) (-1) 1024)),by decide +kernel⟩

private theorem cover19d41 : Certified face19.2 face19.1 (-13) (-1) 256 :=
  merge (-13) (-1) 256 cover19p42 cover19p43 cover19d44 cover19p53

private theorem cover19d37 : Certified face19.2 face19.1 (-7) (-1) 128 :=
  merge (-7) (-1) 128 cover19p38 cover19p39 cover19p40 cover19d41

private theorem cover19p54 : Certified face19.2 face19.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.box (-23) (-9) 512) (.box (-21) (-11) 512) (.box (-21) (-9) 512)) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover19p56 : Certified face19.2 face19.1 (-11) (-3) 256 :=
  ⟨(.split (.box (-23) (-7) 512) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.box (-21) (-7) 512) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.box (-41) (-11) 1024) (.box (-41) (-9) 1024))),by decide +kernel⟩

private theorem cover19p58 : Certified face19.2 face19.1 (-23) (-3) 512 :=
  ⟨(.split (.split (.box (-95) (-15) 2048) (.box (-95) (-13) 2048) (.box (-93) (-15) 2048) (.box (-93) (-13) 2048)) (.split (.split (.box (-191) (-23) 4096) (.box (-191) (-21) 4096) (.box (-189) (-23) 4096) (.box (-189) (-21) 4096)) (.box (-95) (-9) 2048) (.box (-93) (-11) 2048) (.box (-93) (-9) 2048)) (.split (.box (-91) (-15) 2048) (.box (-91) (-13) 2048) (.box (-89) (-15) 2048) (.box (-89) (-13) 2048)) (.split (.box (-91) (-11) 2048) (.box (-91) (-9) 2048) (.box (-89) (-11) 2048) (.box (-89) (-9) 2048))),by decide +kernel⟩

private theorem cover19p59 : Certified face19.2 face19.1 (-23) (-1) 512 :=
  ⟨(.split (.split (.box (-95) (-7) 2048) (.box (-95) (-5) 2048) (.box (-93) (-7) 2048) (.box (-93) (-5) 2048)) (.box (-47) (-1) 1024) (.split (.box (-91) (-7) 2048) (.box (-91) (-5) 2048) (.box (-89) (-7) 2048) (.box (-89) (-5) 2048)) (.box (-45) (-1) 1024)),by decide +kernel⟩

private theorem cover19p60 : Certified face19.2 face19.1 (-21) (-3) 512 :=
  ⟨(.split (.box (-43) (-7) 1024) (.split (.box (-87) (-11) 2048) (.box (-87) (-9) 2048) (.box (-85) (-11) 2048) (.box (-85) (-9) 2048)) (.box (-41) (-7) 1024) (.box (-41) (-5) 1024)),by decide +kernel⟩

private theorem cover19p61 : Certified face19.2 face19.1 (-21) (-1) 512 :=
  ⟨(.split (.box (-43) (-3) 1024) (.box (-43) (-1) 1024) (.box (-41) (-3) 1024) (.box (-41) (-1) 1024)),by decide +kernel⟩

private theorem cover19d57 : Certified face19.2 face19.1 (-11) (-1) 256 :=
  merge (-11) (-1) 256 cover19p58 cover19p59 cover19p60 cover19p61

private theorem cover19p62 : Certified face19.2 face19.1 (-9) (-3) 256 :=
  ⟨(.split (.box (-19) (-7) 512) (.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.box (-37) (-11) 1024) (.box (-37) (-9) 1024)) (.box (-17) (-7) 512) (.split (.box (-35) (-11) 1024) (.box (-35) (-9) 1024) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))),by decide +kernel⟩

private theorem cover19p63 : Certified face19.2 face19.1 (-9) (-1) 256 :=
  ⟨(.split (.split (.box (-39) (-7) 1024) (.box (-39) (-5) 1024) (.box (-37) (-7) 1024) (.box (-37) (-5) 1024)) (.box (-19) (-1) 512) (.split (.box (-35) (-7) 1024) (.box (-35) (-5) 1024) (.box (-33) (-7) 1024) (.box (-33) (-5) 1024)) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover19d55 : Certified face19.2 face19.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover19p56 cover19d57 cover19p62 cover19p63

private theorem cover19d35 : Certified face19.2 face19.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover19p36 cover19d37 cover19p54 cover19d55

private theorem cover19p64 : Certified face19.2 face19.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover19p66 : Certified face19.2 face19.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover19p68 : Certified face19.2 face19.1 (-7) (-3) 256 :=
  ⟨(.split (.box (-15) (-7) 512) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.box (-25) (-11) 1024) (.box (-25) (-9) 1024))),by decide +kernel⟩

private theorem cover19p69 : Certified face19.2 face19.1 (-7) (-1) 256 :=
  ⟨(.split (.split (.box (-31) (-7) 1024) (.box (-31) (-5) 1024) (.box (-29) (-7) 1024) (.box (-29) (-5) 1024)) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.box (-25) (-7) 1024) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover19p70 : Certified face19.2 face19.1 (-5) (-3) 256 :=
  ⟨(.split (.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)) (.split (.box (-23) (-11) 1024) (.box (-23) (-9) 1024) (.box (-21) (-11) 1024) (.box (-21) (-9) 1024)) (.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)) (.split (.box (-19) (-11) 1024) (.box (-19) (-9) 1024) (.box (-17) (-11) 1024) (.box (-17) (-9) 1024))),by decide +kernel⟩

private theorem cover19p71 : Certified face19.2 face19.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.box (-17) (-7) 1024) (.box (-17) (-5) 1024)) (.box (-9) (-1) 512)),by decide +kernel⟩

private theorem cover19d67 : Certified face19.2 face19.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover19p68 cover19p69 cover19p70 cover19p71

private theorem cover19p72 : Certified face19.2 face19.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover19p74 : Certified face19.2 face19.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.box (-15) (-9) 1024) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover19p75 : Certified face19.2 face19.1 (-3) (-1) 256 :=
  ⟨(.split (.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)) (.box (-7) (-1) 512) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem cover19p76 : Certified face19.2 face19.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover19p78 : Certified face19.2 face19.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.box (-5) (-5) 1024)),by decide +kernel⟩

private theorem cover19p79 : Certified face19.2 face19.1 (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.box (-19) (-9) 4096) (.box (-17) (-11) 4096) (.box (-17) (-9) 4096))) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.split (.box (-19) (-7) 4096) (.box (-19) (-5) 4096) (.box (-17) (-7) 4096) (.box (-17) (-5) 4096)) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover19p80 : Certified face19.2 face19.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.box (-3) (-5) 1024) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover19p82 : Certified face19.2 face19.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.split (.box (-31) (-19) 8192) (.box (-31) (-17) 8192) (.box (-29) (-19) 8192) (.box (-29) (-17) 8192)) (.box (-13) (-11) 4096) (.split (.box (-27) (-19) 8192) (.box (-27) (-17) 8192) (.box (-25) (-19) 8192) (.box (-25) (-17) 8192))) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover19p84 : Certified face19.2 face19.1 (-7) (-3) 2048 :=
  ⟨(.split (.split (.box (-31) (-15) 8192) (.box (-31) (-13) 8192) (.box (-29) (-15) 8192) (.box (-29) (-13) 8192)) (.box (-15) (-5) 4096) (.split (.split (.box (-55) (-31) 16384) (.box (-55) (-29) 16384) (.box (-53) (-31) 16384) (.box (-53) (-29) 16384)) (.box (-27) (-13) 8192) (.box (-25) (-15) 8192) (.split (.box (-51) (-27) 16384) (.box (-51) (-25) 16384) (.box (-49) (-27) 16384) (.split (.box (-99) (-51) 32768) (.box (-99) (-49) 32768) (.box (-97) (-51) 32768) (.box (-97) (-49) 32768)))) (.split (.box (-27) (-11) 8192) (.box (-27) (-9) 8192) (.split (.box (-51) (-23) 16384) (.box (-51) (-21) 16384) (.box (-49) (-23) 16384) (.box (-49) (-21) 16384)) (.box (-25) (-9) 8192))),by decide +kernel⟩

private theorem cover19p85 : Certified face19.2 face19.1 (-7) (-1) 2048 :=
  ⟨(.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)),by decide +kernel⟩

private theorem cover19p86 : Certified face19.2 face19.1 (-5) (-3) 2048 :=
  ⟨(.split (.split (.box (-23) (-15) 8192) (.split (.box (-47) (-27) 16384) (.box (-47) (-25) 16384) (.box (-45) (-27) 16384) (.box (-45) (-25) 16384)) (.box (-21) (-15) 8192) (.box (-21) (-13) 8192)) (.split (.split (.split (.box (-95) (-47) 32768) (.box (-95) (-45) 32768) (.box (-93) (-47) 32768) (.box (-93) (-45) 32768)) (.box (-47) (-21) 16384) (.box (-45) (-23) 16384) (.box (-45) (-21) 16384)) (.split (.box (-47) (-19) 16384) (.box (-47) (-17) 16384) (.box (-45) (-19) 16384) (.box (-45) (-17) 16384)) (.box (-21) (-11) 8192) (.split (.box (-43) (-19) 16384) (.box (-43) (-17) 16384) (.box (-41) (-19) 16384) (.box (-41) (-17) 16384))) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)),by decide +kernel⟩

private theorem cover19p87 : Certified face19.2 face19.1 (-5) (-1) 2048 :=
  ⟨(.split (.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.split (.box (-43) (-15) 16384) (.box (-43) (-13) 16384) (.box (-41) (-15) 16384) (.box (-41) (-13) 16384)) (.box (-21) (-5) 8192)) (.split (.box (-23) (-3) 8192) (.box (-23) (-1) 8192) (.box (-21) (-3) 8192) (.box (-21) (-1) 8192)) (.split (.box (-19) (-7) 8192) (.split (.box (-39) (-11) 16384) (.box (-39) (-9) 16384) (.box (-37) (-11) 16384) (.box (-37) (-9) 16384)) (.box (-17) (-7) 8192) (.box (-17) (-5) 8192)) (.split (.split (.box (-39) (-7) 16384) (.box (-39) (-5) 16384) (.box (-37) (-7) 16384) (.box (-37) (-5) 16384)) (.box (-19) (-1) 8192) (.split (.box (-35) (-7) 16384) (.box (-35) (-5) 16384) (.box (-33) (-7) 16384) (.box (-33) (-5) 16384)) (.split (.box (-35) (-3) 16384) (.box (-35) (-1) 16384) (.box (-33) (-3) 16384) (.box (-33) (-1) 16384)))),by decide +kernel⟩

private theorem cover19d83 : Certified face19.2 face19.1 (-3) (-1) 1024 :=
  merge (-3) (-1) 1024 cover19p84 cover19p85 cover19p86 cover19p87

private theorem cover19p88 : Certified face19.2 face19.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover19p89 : Certified face19.2 face19.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.split (.box (-15) (-3) 8192) (.box (-15) (-1) 8192) (.box (-13) (-3) 8192) (.box (-13) (-1) 8192)) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover19d81 : Certified face19.2 face19.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover19p82 cover19d83 cover19p88 cover19p89

private theorem cover19d77 : Certified face19.2 face19.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover19p78 cover19p79 cover19p80 cover19d81

private theorem cover19d73 : Certified face19.2 face19.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover19p74 cover19p75 cover19p76 cover19d77

private theorem cover19d65 : Certified face19.2 face19.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover19p66 cover19d67 cover19p72 cover19d73

private theorem cover19d33 : Certified face19.2 face19.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover19p34 cover19d35 cover19p64 cover19d65

private theorem cover19d21 : Certified face19.2 face19.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover19p22 cover19d23 cover19p32 cover19d33

private theorem cover19d9 : Certified face19.2 face19.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover19p10 cover19d11 cover19p20 cover19d21

private theorem cover19d5 : Certified face19.2 face19.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover19p6 cover19p7 cover19p8 cover19d9

private theorem cover19d1 : Certified face19.2 face19.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover19p2 cover19p3 cover19p4 cover19d5

private theorem cover19p91 : Certified face19.2 face19.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover19p92 : Certified face19.2 face19.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover19p94 : Certified face19.2 face19.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.box (-5) 1 16) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover19p95 : Certified face19.2 face19.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover19p97 : Certified face19.2 face19.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover19p98 : Certified face19.2 face19.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover19p100 : Certified face19.2 face19.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.split (.box (-27) 1 256) (.box (-27) 3 256) (.box (-25) 1 256) (.box (-25) 3 256)) (.split (.box (-27) 5 256) (.box (-27) 7 256) (.box (-25) 5 256) (.box (-25) 7 256))) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover19p101 : Certified face19.2 face19.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover19p104 : Certified face19.2 face19.1 (-7) 1 128 :=
  ⟨(.split (.box (-15) 1 256) (.box (-15) 3 256) (.split (.box (-27) 1 512) (.box (-27) 3 512) (.box (-25) 1 512) (.box (-25) 3 512)) (.box (-13) 3 256)),by decide +kernel⟩

private theorem cover19p105 : Certified face19.2 face19.1 (-7) 3 128 :=
  ⟨(.split (.box (-15) 5 256) (.box (-15) 7 256) (.split (.box (-27) 9 512) (.box (-27) 11 512) (.box (-25) 9 512) (.box (-25) 11 512)) (.box (-13) 7 256)),by decide +kernel⟩

private theorem cover19p106 : Certified face19.2 face19.1 (-5) 1 128 :=
  ⟨(.split (.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)) (.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.split (.box (-35) 5 1024) (.box (-35) 7 1024) (.box (-33) 5 1024) (.box (-33) 7 1024))) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))),by decide +kernel⟩

private theorem cover19p107 : Certified face19.2 face19.1 (-5) 3 128 :=
  ⟨(.split (.split (.box (-23) 9 512) (.box (-23) 11 512) (.box (-21) 9 512) (.box (-21) 11 512)) (.split (.box (-23) 13 512) (.box (-23) 15 512) (.box (-21) 13 512) (.box (-21) 15 512)) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.split (.box (-19) 13 512) (.box (-19) 15 512) (.box (-17) 13 512) (.box (-17) 15 512))),by decide +kernel⟩

private theorem cover19d103 : Certified face19.2 face19.1 (-3) 1 64 :=
  merge (-3) 1 64 cover19p104 cover19p105 cover19p106 cover19p107

private theorem cover19p108 : Certified face19.2 face19.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover19p112 : Certified face19.2 face19.1 (-15) 1 512 :=
  ⟨(.split (.box (-31) 1 1024) (.box (-31) 3 1024) (.box (-29) 1 1024) (.box (-29) 3 1024)),by decide +kernel⟩

private theorem cover19p113 : Certified face19.2 face19.1 (-15) 3 512 :=
  ⟨(.split (.box (-31) 5 1024) (.box (-31) 7 1024) (.box (-29) 5 1024) (.box (-29) 7 1024)),by decide +kernel⟩

private theorem cover19p114 : Certified face19.2 face19.1 (-13) 1 512 :=
  ⟨(.split (.box (-27) 1 1024) (.box (-27) 3 1024) (.box (-25) 1 1024) (.box (-25) 3 1024)),by decide +kernel⟩

private theorem cover19p115 : Certified face19.2 face19.1 (-13) 3 512 :=
  ⟨(.split (.split (.box (-55) 9 2048) (.box (-55) 11 2048) (.box (-53) 9 2048) (.box (-53) 11 2048)) (.split (.box (-55) 13 2048) (.box (-55) 15 2048) (.box (-53) 13 2048) (.box (-53) 15 2048)) (.split (.box (-51) 9 2048) (.box (-51) 11 2048) (.box (-49) 9 2048) (.split (.box (-99) 21 4096) (.box (-99) 23 4096) (.box (-97) 21 4096) (.box (-97) 23 4096))) (.split (.box (-51) 13 2048) (.box (-51) 15 2048) (.split (.box (-99) 25 4096) (.box (-99) 27 4096) (.box (-97) 25 4096) (.box (-97) 27 4096)) (.box (-49) 15 2048))),by decide +kernel⟩

private theorem cover19d111 : Certified face19.2 face19.1 (-7) 1 256 :=
  merge (-7) 1 256 cover19p112 cover19p113 cover19p114 cover19p115

private theorem cover19p116 : Certified face19.2 face19.1 (-7) 3 256 :=
  ⟨(.split (.split (.box (-31) 9 1024) (.box (-31) 11 1024) (.box (-29) 9 1024) (.box (-29) 11 1024)) (.box (-15) 7 512) (.split (.box (-27) 9 1024) (.box (-27) 11 1024) (.box (-25) 9 1024) (.box (-25) 11 1024)) (.box (-13) 7 512)),by decide +kernel⟩

private theorem cover19p117 : Certified face19.2 face19.1 (-5) 1 256 :=
  ⟨(.split (.box (-11) 1 512) (.split (.split (.box (-47) 9 2048) (.split (.box (-95) 21 4096) (.box (-95) 23 4096) (.box (-93) 21 4096) (.box (-93) 23 4096)) (.box (-45) 9 2048) (.box (-45) 11 2048)) (.split (.split (.box (-95) 25 4096) (.box (-95) 27 4096) (.box (-93) 25 4096) (.box (-93) 27 4096)) (.box (-47) 15 2048) (.box (-45) 13 2048) (.box (-45) 15 2048)) (.box (-21) 5 1024) (.split (.box (-43) 13 2048) (.box (-43) 15 2048) (.box (-41) 13 2048) (.box (-41) 15 2048))) (.box (-9) 1 512) (.box (-9) 3 512)),by decide +kernel⟩

private theorem cover19p118 : Certified face19.2 face19.1 (-5) 3 256 :=
  ⟨(.split (.split (.box (-23) 9 1024) (.box (-23) 11 1024) (.box (-21) 9 1024) (.box (-21) 11 1024)) (.box (-11) 7 512) (.split (.box (-19) 9 1024) (.box (-19) 11 1024) (.box (-17) 9 1024) (.box (-17) 11 1024)) (.box (-9) 7 512)),by decide +kernel⟩

private theorem cover19d110 : Certified face19.2 face19.1 (-3) 1 128 :=
  merge (-3) 1 128 cover19d111 cover19p116 cover19p117 cover19p118

private theorem cover19p119 : Certified face19.2 face19.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.box (-5) 7 256)),by decide +kernel⟩

private theorem cover19p121 : Certified face19.2 face19.1 (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.box (-5) 3 512)),by decide +kernel⟩

private theorem cover19p122 : Certified face19.2 face19.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem cover19p124 : Certified face19.2 face19.1 (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem cover19p125 : Certified face19.2 face19.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover19p127 : Certified face19.2 face19.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.split (.box (-19) 1 8192) (.box (-19) 3 8192) (.split (.box (-35) 1 16384) (.box (-35) 3 16384) (.box (-33) 1 16384) (.box (-33) 3 16384)) (.box (-17) 3 8192)) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem cover19p128 : Certified face19.2 face19.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover19p131 : Certified face19.2 face19.1 (-7) 1 4096 :=
  ⟨(.split (.split (.box (-31) 1 16384) (.box (-31) 3 16384) (.box (-29) 1 16384) (.box (-29) 3 16384)) (.split (.split (.box (-63) 9 32768) (.box (-63) 11 32768) (.box (-61) 9 32768) (.box (-61) 11 32768)) (.box (-31) 7 16384) (.box (-29) 5 16384) (.split (.box (-59) 13 32768) (.box (-59) 15 32768) (.box (-57) 13 32768) (.box (-57) 15 32768))) (.box (-13) 1 8192) (.split (.box (-27) 5 16384) (.box (-27) 7 16384) (.box (-25) 5 16384) (.box (-25) 7 16384))),by decide +kernel⟩

private theorem cover19p132 : Certified face19.2 face19.1 (-7) 3 4096 :=
  ⟨(.split (.split (.box (-31) 9 16384) (.box (-31) 11 16384) (.split (.box (-59) 17 32768) (.box (-59) 19 32768) (.box (-57) 17 32768) (.box (-57) 19 32768)) (.box (-29) 11 16384)) (.box (-15) 7 8192) (.split (.split (.box (-55) 17 32768) (.box (-55) 19 32768) (.box (-53) 17 32768) (.box (-53) 19 32768)) (.split (.box (-55) 21 32768) (.box (-55) 23 32768) (.box (-53) 21 32768) (.box (-53) 23 32768)) (.box (-25) 9 16384) (.box (-25) 11 16384)) (.split (.split (.box (-55) 25 32768) (.box (-55) 27 32768) (.box (-53) 25 32768) (.box (-53) 27 32768)) (.box (-27) 15 16384) (.split (.box (-51) 25 32768) (.box (-51) 27 32768) (.box (-49) 25 32768) (.box (-49) 27 32768)) (.split (.box (-51) 29 32768) (.box (-51) 31 32768) (.box (-49) 29 32768) (.box (-49) 31 32768)))),by decide +kernel⟩

private theorem cover19p133 : Certified face19.2 face19.1 (-5) 1 4096 :=
  ⟨(.box (-5) 1 4096),by decide +kernel⟩

private theorem cover19p134 : Certified face19.2 face19.1 (-5) 3 4096 :=
  ⟨(.split (.box (-11) 5 8192) (.split (.box (-23) 13 16384) (.split (.box (-47) 29 32768) (.box (-47) 31 32768) (.box (-45) 29 32768) (.box (-45) 31 32768)) (.box (-21) 13 16384) (.box (-21) 15 16384)) (.box (-9) 5 8192) (.box (-9) 7 8192)),by decide +kernel⟩

private theorem cover19d130 : Certified face19.2 face19.1 (-3) 1 2048 :=
  merge (-3) 1 2048 cover19p131 cover19p132 cover19p133 cover19p134

private theorem cover19p136 : Certified face19.2 face19.1 (-7) 5 4096 :=
  ⟨(.split (.box (-15) 9 8192) (.box (-15) 11 8192) (.split (.box (-27) 17 16384) (.box (-27) 19 16384) (.split (.box (-51) 33 32768) (.box (-51) 35 32768) (.box (-49) 33 32768) (.box (-49) 35 32768)) (.box (-25) 19 16384)) (.box (-13) 11 8192)),by decide +kernel⟩

private theorem cover19p137 : Certified face19.2 face19.1 (-7) 7 4096 :=
  ⟨(.box (-7) 7 4096),by decide +kernel⟩

private theorem cover19p139 : Certified face19.2 face19.1 (-11) 9 8192 :=
  ⟨(.split (.split (.box (-47) 33 32768) (.box (-47) 35 32768) (.box (-45) 33 32768) (.box (-45) 35 32768)) (.split (.box (-47) 37 32768) (.box (-47) 39 32768) (.box (-45) 37 32768) (.box (-45) 39 32768)) (.box (-21) 17 16384) (.split (.box (-43) 37 32768) (.box (-43) 39 32768) (.box (-41) 37 32768) (.box (-41) 39 32768))),by decide +kernel⟩

private theorem cover19p140 : Certified face19.2 face19.1 (-11) 11 8192 :=
  ⟨(.split (.split (.box (-47) 41 32768) (.box (-47) 43 32768) (.box (-45) 41 32768) (.box (-45) 43 32768)) (.box (-23) 23 16384) (.split (.box (-43) 41 32768) (.box (-43) 43 32768) (.box (-41) 41 32768) (.box (-41) 43 32768)) (.split (.box (-43) 45 32768) (.box (-43) 47 32768) (.box (-41) 45 32768) (.box (-41) 47 32768))),by decide +kernel⟩

private theorem cover19p141 : Certified face19.2 face19.1 (-9) 9 8192 :=
  ⟨(.box (-9) 9 8192),by decide +kernel⟩

private theorem cover19p142 : Certified face19.2 face19.1 (-9) 11 8192 :=
  ⟨(.split (.box (-19) 21 16384) (.split (.box (-39) 45 32768) (.box (-39) 47 32768) (.box (-37) 45 32768) (.box (-37) 47 32768)) (.box (-17) 21 16384) (.box (-17) 23 16384)),by decide +kernel⟩

private theorem cover19d138 : Certified face19.2 face19.1 (-5) 5 4096 :=
  merge (-5) 5 4096 cover19p139 cover19p140 cover19p141 cover19p142

private theorem cover19p143 : Certified face19.2 face19.1 (-5) 7 4096 :=
  ⟨(.split (.split (.box (-23) 25 16384) (.box (-23) 27 16384) (.split (.box (-43) 49 32768) (.box (-43) 51 32768) (.box (-41) 49 32768) (.box (-41) 51 32768)) (.box (-21) 27 16384)) (.box (-11) 15 8192) (.split (.split (.box (-39) 49 32768) (.box (-39) 51 32768) (.box (-37) 49 32768) (.box (-37) 51 32768)) (.split (.box (-39) 53 32768) (.box (-39) 55 32768) (.box (-37) 53 32768) (.box (-37) 55 32768)) (.box (-17) 25 16384) (.split (.box (-35) 53 32768) (.box (-35) 55 32768) (.box (-33) 53 32768) (.box (-33) 55 32768))) (.split (.box (-19) 29 16384) (.box (-19) 31 16384) (.split (.box (-35) 57 32768) (.box (-35) 59 32768) (.box (-33) 57 32768) (.box (-33) 59 32768)) (.split (.box (-35) 61 32768) (.box (-35) 63 32768) (.box (-33) 61 32768) (.box (-33) 63 32768)))),by decide +kernel⟩

private theorem cover19d135 : Certified face19.2 face19.1 (-3) 3 2048 :=
  merge (-3) 3 2048 cover19p136 cover19p137 cover19d138 cover19p143

private theorem cover19p144 : Certified face19.2 face19.1 (-1) 1 2048 :=
  ⟨(.split (.box (-3) 1 4096) (.box (-3) 3 4096) (.box (-1) 1 4096) (.box (-1) 3 4096)),by decide +kernel⟩

private theorem cover19p145 : Certified face19.2 face19.1 (-1) 3 2048 :=
  ⟨(.split (.box (-3) 5 4096) (.split (.box (-7) 13 8192) (.split (.box (-15) 29 16384) (.split (.box (-31) 61 32768) (.box (-31) 63 32768) (.box (-29) 61 32768) (.box (-29) 63 32768)) (.box (-13) 29 16384) (.box (-13) 31 16384)) (.box (-5) 13 8192) (.box (-5) 15 8192)) (.box (-1) 5 4096) (.box (-1) 7 4096)),by decide +kernel⟩

private theorem cover19d129 : Certified face19.2 face19.1 (-1) 1 1024 :=
  merge (-1) 1 1024 cover19d130 cover19d135 cover19p144 cover19p145

private theorem cover19p147 : Certified face19.2 face19.1 (-3) 5 2048 :=
  ⟨(.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.split (.box (-11) 17 8192) (.box (-11) 19 8192) (.split (.box (-19) 33 16384) (.box (-19) 35 16384) (.box (-17) 33 16384) (.box (-17) 35 16384)) (.box (-9) 19 8192)) (.box (-5) 11 4096)),by decide +kernel⟩

private theorem cover19p148 : Certified face19.2 face19.1 (-3) 7 2048 :=
  ⟨(.box (-3) 7 2048),by decide +kernel⟩

private theorem cover19p150 : Certified face19.2 face19.1 (-3) 9 4096 :=
  ⟨(.split (.split (.split (.box (-31) 65 32768) (.box (-31) 67 32768) (.box (-29) 65 32768) (.box (-29) 67 32768)) (.split (.box (-31) 69 32768) (.box (-31) 71 32768) (.box (-29) 69 32768) (.box (-29) 71 32768)) (.box (-13) 33 16384) (.box (-13) 35 16384)) (.split (.box (-15) 37 16384) (.box (-15) 39 16384) (.split (.box (-27) 73 32768) (.box (-27) 75 32768) (.box (-25) 73 32768) (.box (-25) 75 32768)) (.box (-13) 39 16384)) (.box (-5) 17 8192) (.split (.box (-11) 37 16384) (.box (-11) 39 16384) (.box (-9) 37 16384) (.box (-9) 39 16384))),by decide +kernel⟩

private theorem cover19p151 : Certified face19.2 face19.1 (-3) 11 4096 :=
  ⟨(.split (.split (.box (-15) 41 16384) (.box (-15) 43 16384) (.box (-13) 41 16384) (.box (-13) 43 16384)) (.box (-7) 23 8192) (.split (.box (-11) 41 16384) (.box (-11) 43 16384) (.box (-9) 41 16384) (.box (-9) 43 16384)) (.split (.box (-11) 45 16384) (.box (-11) 47 16384) (.box (-9) 45 16384) (.box (-9) 47 16384))),by decide +kernel⟩

private theorem cover19p152 : Certified face19.2 face19.1 (-1) 9 4096 :=
  ⟨(.box (-1) 9 4096),by decide +kernel⟩

private theorem cover19p153 : Certified face19.2 face19.1 (-1) 11 4096 :=
  ⟨(.split (.box (-3) 21 8192) (.split (.box (-7) 45 16384) (.box (-7) 47 16384) (.box (-5) 45 16384) (.box (-5) 47 16384)) (.box (-1) 21 8192) (.box (-1) 23 8192)),by decide +kernel⟩

private theorem cover19d149 : Certified face19.2 face19.1 (-1) 5 2048 :=
  merge (-1) 5 2048 cover19p150 cover19p151 cover19p152 cover19p153

private theorem cover19p155 : Certified face19.2 face19.1 (-3) 13 4096 :=
  ⟨(.split (.box (-7) 25 8192) (.box (-7) 27 8192) (.split (.box (-11) 49 16384) (.box (-11) 51 16384) (.box (-9) 49 16384) (.box (-9) 51 16384)) (.split (.box (-11) 53 16384) (.box (-11) 55 16384) (.box (-9) 53 16384) (.box (-9) 55 16384))),by decide +kernel⟩

private theorem cover19p156 : Certified face19.2 face19.1 (-3) 15 4096 :=
  ⟨(.split (.box (-7) 29 8192) (.box (-7) 31 8192) (.box (-5) 29 8192) (.box (-5) 31 8192)),by decide +kernel⟩

private theorem cover19p157 : Certified face19.2 face19.1 (-1) 13 4096 :=
  ⟨(.split (.split (.box (-7) 49 16384) (.box (-7) 51 16384) (.box (-5) 49 16384) (.box (-5) 51 16384)) (.split (.box (-7) 53 16384) (.box (-7) 55 16384) (.box (-5) 53 16384) (.box (-5) 55 16384)) (.box (-1) 25 8192) (.split (.box (-3) 53 16384) (.box (-3) 55 16384) (.box (-1) 53 16384) (.box (-1) 55 16384))),by decide +kernel⟩

private theorem cover19p158 : Certified face19.2 face19.1 (-1) 15 4096 :=
  ⟨(.split (.split (.box (-7) 57 16384) (.box (-7) 59 16384) (.box (-5) 57 16384) (.box (-5) 59 16384)) (.split (.box (-7) 61 16384) (.box (-7) 63 16384) (.box (-5) 61 16384) (.box (-5) 63 16384)) (.split (.box (-3) 57 16384) (.box (-3) 59 16384) (.box (-1) 57 16384) (.box (-1) 59 16384)) (.split (.split (.box (-7) 121 32768) (.box (-7) 123 32768) (.box (-5) 121 32768) (.box (-5) 123 32768)) (.split (.box (-7) 125 32768) (.box (-7) 127 32768) (.box (-5) 125 32768) (.box (-5) 127 32768)) (.box (-1) 61 16384) (.box (-1) 63 16384))),by decide +kernel⟩

private theorem cover19d154 : Certified face19.2 face19.1 (-1) 7 2048 :=
  merge (-1) 7 2048 cover19p155 cover19p156 cover19p157 cover19p158

private theorem cover19d146 : Certified face19.2 face19.1 (-1) 3 1024 :=
  merge (-1) 3 1024 cover19p147 cover19p148 cover19d149 cover19d154

private theorem cover19d126 : Certified face19.2 face19.1 (-1) 1 512 :=
  merge (-1) 1 512 cover19p127 cover19p128 cover19d129 cover19d146

private theorem cover19p160 : Certified face19.2 face19.1 (-3) 5 1024 :=
  ⟨(.box (-3) 5 1024),by decide +kernel⟩

private theorem cover19p161 : Certified face19.2 face19.1 (-3) 7 1024 :=
  ⟨(.box (-3) 7 1024),by decide +kernel⟩

private theorem cover19p163 : Certified face19.2 face19.1 (-3) 9 2048 :=
  ⟨(.box (-3) 9 2048),by decide +kernel⟩

private theorem cover19p164 : Certified face19.2 face19.1 (-3) 11 2048 :=
  ⟨(.box (-3) 11 2048),by decide +kernel⟩

private theorem cover19p166 : Certified face19.2 face19.1 (-3) 17 4096 :=
  ⟨(.box (-3) 17 4096),by decide +kernel⟩

private theorem cover19p167 : Certified face19.2 face19.1 (-3) 19 4096 :=
  ⟨(.box (-3) 19 4096),by decide +kernel⟩

private theorem cover19p168 : Certified face19.2 face19.1 (-1) 17 4096 :=
  ⟨(.split (.box (-3) 33 8192) (.box (-3) 35 8192) (.split (.split (.box (-7) 129 32768) (.box (-7) 131 32768) (.box (-5) 129 32768) (.box (-5) 131 32768)) (.box (-3) 67 16384) (.split (.box (-3) 129 32768) (.box (-3) 131 32768) (.box (-1) 129 32768) (.box (-1) 131 32768)) (.split (.box (-3) 133 32768) (.box (-3) 135 32768) (.box (-1) 133 32768) (.box (-1) 135 32768))) (.split (.box (-3) 69 16384) (.box (-3) 71 16384) (.split (.box (-3) 137 32768) (.box (-3) 139 32768) (.box (-1) 137 32768) (.box (-1) 139 32768)) (.split (.box (-3) 141 32768) (.box (-3) 143 32768) (.box (-1) 141 32768) (.box (-1) 143 32768)))),by decide +kernel⟩

private theorem cover19p169 : Certified face19.2 face19.1 (-1) 19 4096 :=
  ⟨(.split (.box (-3) 37 8192) (.box (-3) 39 8192) (.split (.box (-3) 73 16384) (.box (-3) 75 16384) (.split (.box (-3) 145 32768) (.box (-3) 147 32768) (.box (-1) 145 32768) (.box (-1) 147 32768)) (.box (-1) 75 16384)) (.split (.box (-3) 77 16384) (.box (-3) 79 16384) (.box (-1) 77 16384) (.box (-1) 79 16384))),by decide +kernel⟩

private theorem cover19d165 : Certified face19.2 face19.1 (-1) 9 2048 :=
  merge (-1) 9 2048 cover19p166 cover19p167 cover19p168 cover19p169

private theorem cover19p170 : Certified face19.2 face19.1 (-1) 11 2048 :=
  ⟨(.split (.box (-3) 21 4096) (.box (-3) 23 4096) (.split (.box (-3) 41 8192) (.box (-3) 43 8192) (.box (-1) 41 8192) (.box (-1) 43 8192)) (.box (-1) 23 4096)),by decide +kernel⟩

private theorem cover19d162 : Certified face19.2 face19.1 (-1) 5 1024 :=
  merge (-1) 5 1024 cover19p163 cover19p164 cover19d165 cover19p170

private theorem cover19p171 : Certified face19.2 face19.1 (-1) 7 1024 :=
  ⟨(.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.split (.box (-3) 25 4096) (.box (-3) 27 4096) (.box (-1) 25 4096) (.box (-1) 27 4096)) (.box (-1) 15 2048)),by decide +kernel⟩

private theorem cover19d159 : Certified face19.2 face19.1 (-1) 3 512 :=
  merge (-1) 3 512 cover19p160 cover19p161 cover19d162 cover19p171

private theorem cover19d123 : Certified face19.2 face19.1 (-1) 1 256 :=
  merge (-1) 1 256 cover19p124 cover19p125 cover19d126 cover19d159

private theorem cover19p172 : Certified face19.2 face19.1 (-1) 3 256 :=
  ⟨(.split (.box (-3) 5 512) (.box (-3) 7 512) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover19d120 : Certified face19.2 face19.1 (-1) 1 128 :=
  merge (-1) 1 128 cover19p121 cover19p122 cover19d123 cover19p172

private theorem cover19p173 : Certified face19.2 face19.1 (-1) 3 128 :=
  ⟨(.split (.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)) (.box (-3) 7 256) (.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))) (.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024)))),by decide +kernel⟩

private theorem cover19d109 : Certified face19.2 face19.1 (-1) 1 64 :=
  merge (-1) 1 64 cover19d110 cover19p119 cover19d120 cover19p173

private theorem cover19p174 : Certified face19.2 face19.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover19d102 : Certified face19.2 face19.1 (-1) 1 32 :=
  merge (-1) 1 32 cover19d103 cover19p108 cover19d109 cover19p174

private theorem cover19p175 : Certified face19.2 face19.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover19d99 : Certified face19.2 face19.1 (-1) 1 16 :=
  merge (-1) 1 16 cover19p100 cover19p101 cover19d102 cover19p175

private theorem cover19p176 : Certified face19.2 face19.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover19d96 : Certified face19.2 face19.1 (-1) 1 8 :=
  merge (-1) 1 8 cover19p97 cover19p98 cover19d99 cover19p176

private theorem cover19p177 : Certified face19.2 face19.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover19d93 : Certified face19.2 face19.1 (-1) 1 4 :=
  merge (-1) 1 4 cover19p94 cover19p95 cover19d96 cover19p177

private theorem cover19p178 : Certified face19.2 face19.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover19d90 : Certified face19.2 face19.1 (-1) 1 2 :=
  merge (-1) 1 2 cover19p91 cover19p92 cover19d93 cover19p178

private theorem cover19p180 : Certified face19.2 face19.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover19p182 : Certified face19.2 face19.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover19p184 : Certified face19.2 face19.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover19p186 : Certified face19.2 face19.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover19p187 : Certified face19.2 face19.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover19p188 : Certified face19.2 face19.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover19p189 : Certified face19.2 face19.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover19d185 : Certified face19.2 face19.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover19p186 cover19p187 cover19p188 cover19p189

private theorem cover19p190 : Certified face19.2 face19.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover19p191 : Certified face19.2 face19.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover19d183 : Certified face19.2 face19.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover19p184 cover19d185 cover19p190 cover19p191

private theorem cover19p192 : Certified face19.2 face19.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover19p193 : Certified face19.2 face19.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover19d181 : Certified face19.2 face19.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover19p182 cover19d183 cover19p192 cover19p193

private theorem cover19p194 : Certified face19.2 face19.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover19p195 : Certified face19.2 face19.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover19d179 : Certified face19.2 face19.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover19p180 cover19d181 cover19p194 cover19p195

private theorem cover19p204 : Certified face19.2 face19.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)) (.split (.box 1 13 4096) (.split (.box 1 29 8192) (.box 1 31 8192) (.box 3 29 8192) (.box 3 31 8192)) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover19p208 : Certified face19.2 face19.1 1 17 4096 :=
  ⟨(.split (.split (.box 1 65 16384) (.box 1 67 16384) (.box 3 65 16384) (.box 3 67 16384)) (.split (.split (.box 1 137 32768) (.box 1 139 32768) (.box 3 137 32768) (.box 3 139 32768)) (.split (.box 1 141 32768) (.box 1 143 32768) (.box 3 141 32768) (.box 3 143 32768)) (.box 3 69 16384) (.box 3 71 16384)) (.box 3 33 8192) (.box 3 35 8192)),by decide +kernel⟩

private theorem cover19p210 : Certified face19.2 face19.1 1 37 8192 :=
  ⟨(.split (.split (.box 1 145 32768) (.box 1 147 32768) (.box 3 145 32768) (.box 3 147 32768)) (.split (.box 1 149 32768) (.box 1 151 32768) (.box 3 149 32768) (.split (.box 5 301 65536) (.box 5 303 65536) (.box 7 301 65536) (.box 7 303 65536))) (.split (.box 5 145 32768) (.box 5 147 32768) (.box 7 145 32768) (.box 7 147 32768)) (.split (.box 5 149 32768) (.box 5 151 32768) (.box 7 149 32768) (.box 7 151 32768))),by decide +kernel⟩

private theorem cover19p212 : Certified face19.2 face19.1 1 77 16384 :=
  ⟨(.split (.box 1 153 32768) (.box 1 155 32768) (.split (.box 5 305 65536) (.box 5 307 65536) (.box 7 305 65536) (.box 7 307 65536)) (.split (.box 5 309 65536) (.box 5 311 65536) (.box 7 309 65536) (.box 7 311 65536))),by decide +kernel⟩

private theorem cover19p213 : Certified face19.2 face19.1 1 79 16384 :=
  ⟨(.split (.box 1 157 32768) (.box 1 159 32768) (.box 3 157 32768) (.box 3 159 32768)),by decide +kernel⟩

private theorem cover19p214 : Certified face19.2 face19.1 3 77 16384 :=
  ⟨(.split (.split (.box 9 305 65536) (.box 9 307 65536) (.box 11 305 65536) (.box 11 307 65536)) (.split (.box 9 309 65536) (.box 9 311 65536) (.box 11 309 65536) (.box 11 311 65536)) (.box 7 153 32768) (.box 7 155 32768)),by decide +kernel⟩

private theorem cover19p215 : Certified face19.2 face19.1 3 79 16384 :=
  ⟨(.split (.split (.box 9 313 65536) (.box 9 315 65536) (.box 11 313 65536) (.box 11 315 65536)) (.split (.box 9 317 65536) (.box 9 319 65536) (.box 11 317 65536) (.box 11 319 65536)) (.split (.box 13 313 65536) (.box 13 315 65536) (.box 15 313 65536) (.box 15 315 65536)) (.split (.box 13 317 65536) (.box 13 319 65536) (.box 15 317 65536) (.box 15 319 65536))),by decide +kernel⟩

private theorem cover19d211 : Certified face19.2 face19.1 1 39 8192 :=
  merge 1 39 8192 cover19p212 cover19p213 cover19p214 cover19p215

private theorem cover19p216 : Certified face19.2 face19.1 3 37 8192 :=
  ⟨(.split (.box 5 73 16384) (.box 5 75 16384) (.box 7 73 16384) (.box 7 75 16384)),by decide +kernel⟩

private theorem cover19p217 : Certified face19.2 face19.1 3 39 8192 :=
  ⟨(.split (.box 5 77 16384) (.split (.box 9 157 32768) (.box 9 159 32768) (.box 11 157 32768) (.box 11 159 32768)) (.box 7 77 16384) (.box 7 79 16384)),by decide +kernel⟩

private theorem cover19d209 : Certified face19.2 face19.1 1 19 4096 :=
  merge 1 19 4096 cover19p210 cover19d211 cover19p216 cover19p217

private theorem cover19p218 : Certified face19.2 face19.1 3 17 4096 :=
  ⟨(.box 3 17 4096),by decide +kernel⟩

private theorem cover19p219 : Certified face19.2 face19.1 3 19 4096 :=
  ⟨(.split (.box 5 37 8192) (.box 5 39 8192) (.box 7 37 8192) (.box 7 39 8192)),by decide +kernel⟩

private theorem cover19d207 : Certified face19.2 face19.1 1 9 2048 :=
  merge 1 9 2048 cover19p208 cover19d209 cover19p218 cover19p219

private theorem cover19p223 : Certified face19.2 face19.1 1 81 16384 :=
  ⟨(.box 1 81 16384),by decide +kernel⟩

private theorem cover19p224 : Certified face19.2 face19.1 1 83 16384 :=
  ⟨(.box 1 83 16384),by decide +kernel⟩

private theorem cover19p225 : Certified face19.2 face19.1 3 81 16384 :=
  ⟨(.split (.split (.box 9 321 65536) (.box 9 323 65536) (.box 11 321 65536) (.box 11 323 65536)) (.split (.box 9 325 65536) (.box 9 327 65536) (.box 11 325 65536) (.box 11 327 65536)) (.split (.box 13 321 65536) (.split (.box 25 645 131072) (.box 25 647 131072) (.box 27 645 131072) (.box 27 647 131072)) (.box 15 321 65536) (.box 15 323 65536)) (.split (.split (.box 25 649 131072) (.box 25 651 131072) (.box 27 649 131072) (.box 27 651 131072)) (.split (.box 25 653 131072) (.box 25 655 131072) (.box 27 653 131072) (.box 27 655 131072)) (.split (.box 29 649 131072) (.box 29 651 131072) (.box 31 649 131072) (.box 31 651 131072)) (.split (.box 29 653 131072) (.box 29 655 131072) (.box 31 653 131072) (.box 31 655 131072)))),by decide +kernel⟩

private theorem cover19p226 : Certified face19.2 face19.1 3 83 16384 :=
  ⟨(.split (.box 5 165 32768) (.box 5 167 32768) (.split (.box 13 329 65536) (.box 13 331 65536) (.split (.box 29 657 131072) (.box 29 659 131072) (.box 31 657 131072) (.box 31 659 131072)) (.split (.box 29 661 131072) (.box 29 663 131072) (.box 31 661 131072) (.box 31 663 131072))) (.split (.box 13 333 65536) (.box 13 335 65536) (.split (.box 29 665 131072) (.box 29 667 131072) (.box 31 665 131072) (.box 31 667 131072)) (.split (.box 29 669 131072) (.box 29 671 131072) (.box 31 669 131072) (.box 31 671 131072)))),by decide +kernel⟩

private theorem cover19d222 : Certified face19.2 face19.1 1 41 8192 :=
  merge 1 41 8192 cover19p223 cover19p224 cover19p225 cover19p226

private theorem cover19p227 : Certified face19.2 face19.1 1 43 8192 :=
  ⟨(.split (.box 1 85 16384) (.box 1 87 16384) (.split (.box 5 169 32768) (.box 5 171 32768) (.split (.box 13 337 65536) (.box 13 339 65536) (.box 15 337 65536) (.box 15 339 65536)) (.box 7 171 32768)) (.split (.box 5 173 32768) (.box 5 175 32768) (.box 7 173 32768) (.box 7 175 32768))),by decide +kernel⟩

private theorem cover19p229 : Certified face19.2 face19.1 5 81 16384 :=
  ⟨(.split (.box 9 161 32768) (.split (.box 17 325 65536) (.box 17 327 65536) (.box 19 325 65536) (.box 19 327 65536)) (.box 11 161 32768) (.box 11 163 32768)),by decide +kernel⟩

private theorem cover19p231 : Certified face19.2 face19.1 9 165 32768 :=
  ⟨(.split (.split (.box 33 657 131072) (.box 33 659 131072) (.box 35 657 131072) (.box 35 659 131072)) (.split (.box 33 661 131072) (.box 33 663 131072) (.box 35 661 131072) (.box 35 663 131072)) (.box 19 329 65536) (.box 19 331 65536)),by decide +kernel⟩

private theorem cover19p232 : Certified face19.2 face19.1 9 167 32768 :=
  ⟨(.split (.split (.box 33 665 131072) (.box 33 667 131072) (.box 35 665 131072) (.box 35 667 131072)) (.split (.split (.box 65 1337 262144) (.box 65 1339 262144) (.box 67 1337 262144) (.box 67 1339 262144)) (.split (.box 65 1341 262144) (.box 65 1343 262144) (.box 67 1341 262144) (.box 67 1343 262144)) (.box 35 669 131072) (.split (.box 69 1341 262144) (.box 69 1343 262144) (.box 71 1341 262144) (.box 71 1343 262144))) (.box 19 333 65536) (.split (.box 37 669 131072) (.box 37 671 131072) (.box 39 669 131072) (.box 39 671 131072))),by decide +kernel⟩

private theorem cover19p233 : Certified face19.2 face19.1 11 165 32768 :=
  ⟨(.box 11 165 32768),by decide +kernel⟩

private theorem cover19p234 : Certified face19.2 face19.1 11 167 32768 :=
  ⟨(.box 11 167 32768),by decide +kernel⟩

private theorem cover19d230 : Certified face19.2 face19.1 5 83 16384 :=
  merge 5 83 16384 cover19p231 cover19p232 cover19p233 cover19p234

private theorem cover19p235 : Certified face19.2 face19.1 7 81 16384 :=
  ⟨(.box 7 81 16384),by decide +kernel⟩

private theorem cover19p236 : Certified face19.2 face19.1 7 83 16384 :=
  ⟨(.box 7 83 16384),by decide +kernel⟩

private theorem cover19d228 : Certified face19.2 face19.1 3 41 8192 :=
  merge 3 41 8192 cover19p229 cover19d230 cover19p235 cover19p236

private theorem cover19p240 : Certified face19.2 face19.1 17 337 65536 :=
  ⟨(.split (.box 33 673 131072) (.box 33 675 131072) (.split (.box 69 1345 262144) (.box 69 1347 262144) (.box 71 1345 262144) (.box 71 1347 262144)) (.split (.box 69 1349 262144) (.box 69 1351 262144) (.box 71 1349 262144) (.box 71 1351 262144))),by decide +kernel⟩

private theorem cover19p241 : Certified face19.2 face19.1 17 339 65536 :=
  ⟨(.split (.box 33 677 131072) (.box 33 679 131072) (.split (.box 69 1353 262144) (.box 69 1355 262144) (.box 71 1353 262144) (.box 71 1355 262144)) (.split (.box 69 1357 262144) (.box 69 1359 262144) (.box 71 1357 262144) (.box 71 1359 262144))),by decide +kernel⟩

private theorem cover19p242 : Certified face19.2 face19.1 19 337 65536 :=
  ⟨(.split (.box 37 673 131072) (.split (.box 73 1349 262144) (.box 73 1351 262144) (.box 75 1349 262144) (.box 75 1351 262144)) (.box 39 673 131072) (.box 39 675 131072)),by decide +kernel⟩

private theorem cover19p243 : Certified face19.2 face19.1 19 339 65536 :=
  ⟨(.split (.split (.box 73 1353 262144) (.box 73 1355 262144) (.box 75 1353 262144) (.box 75 1355 262144)) (.split (.box 73 1357 262144) (.box 73 1359 262144) (.box 75 1357 262144) (.box 75 1359 262144)) (.box 39 677 131072) (.box 39 679 131072)),by decide +kernel⟩

private theorem cover19d239 : Certified face19.2 face19.1 9 169 32768 :=
  merge 9 169 32768 cover19p240 cover19p241 cover19p242 cover19p243

private theorem cover19p245 : Certified face19.2 face19.1 17 341 65536 :=
  ⟨(.split (.box 33 681 131072) (.box 33 683 131072) (.box 35 681 131072) (.box 35 683 131072)),by decide +kernel⟩

private theorem cover19p246 : Certified face19.2 face19.1 17 343 65536 :=
  ⟨(.split (.box 33 685 131072) (.box 33 687 131072) (.box 35 685 131072) (.box 35 687 131072)),by decide +kernel⟩

private theorem cover19p247 : Certified face19.2 face19.1 19 341 65536 :=
  ⟨(.split (.split (.box 73 1361 262144) (.box 73 1363 262144) (.box 75 1361 262144) (.box 75 1363 262144)) (.split (.box 73 1365 262144) (.box 73 1367 262144) (.box 75 1365 262144) (.box 75 1367 262144)) (.split (.box 77 1361 262144) (.box 77 1363 262144) (.box 79 1361 262144) (.box 79 1363 262144)) (.split (.box 77 1365 262144) (.box 77 1367 262144) (.box 79 1365 262144) (.box 79 1367 262144))),by decide +kernel⟩

private theorem cover19p248 : Certified face19.2 face19.1 19 343 65536 :=
  ⟨(.split (.split (.box 73 1369 262144) (.box 73 1371 262144) (.box 75 1369 262144) (.box 75 1371 262144)) (.box 37 687 131072) (.split (.box 77 1369 262144) (.box 77 1371 262144) (.box 79 1369 262144) (.box 79 1371 262144)) (.split (.box 77 1373 262144) (.box 77 1375 262144) (.box 79 1373 262144) (.box 79 1375 262144))),by decide +kernel⟩

private theorem cover19d244 : Certified face19.2 face19.1 9 171 32768 :=
  merge 9 171 32768 cover19p245 cover19p246 cover19p247 cover19p248

private theorem cover19p249 : Certified face19.2 face19.1 11 169 32768 :=
  ⟨(.split (.box 21 337 65536) (.box 21 339 65536) (.box 23 337 65536) (.box 23 339 65536)),by decide +kernel⟩

private theorem cover19p250 : Certified face19.2 face19.1 11 171 32768 :=
  ⟨(.split (.split (.box 41 681 131072) (.box 41 683 131072) (.box 43 681 131072) (.box 43 683 131072)) (.split (.box 41 685 131072) (.box 41 687 131072) (.box 43 685 131072) (.box 43 687 131072)) (.box 23 341 65536) (.box 23 343 65536)),by decide +kernel⟩

private theorem cover19d238 : Certified face19.2 face19.1 5 85 16384 :=
  merge 5 85 16384 cover19d239 cover19d244 cover19p249 cover19p250

private theorem cover19p252 : Certified face19.2 face19.1 9 173 32768 :=
  ⟨(.split (.box 17 345 65536) (.box 17 347 65536) (.split (.box 37 689 131072) (.box 37 691 131072) (.split (.box 77 1377 262144) (.box 77 1379 262144) (.box 79 1377 262144) (.box 79 1379 262144)) (.box 39 691 131072)) (.split (.box 37 693 131072) (.box 37 695 131072) (.box 39 693 131072) (.box 39 695 131072))),by decide +kernel⟩

private theorem cover19p253 : Certified face19.2 face19.1 9 175 32768 :=
  ⟨(.split (.box 17 349 65536) (.box 17 351 65536) (.split (.box 37 697 131072) (.box 37 699 131072) (.box 39 697 131072) (.box 39 699 131072)) (.box 19 351 65536)),by decide +kernel⟩

private theorem cover19p254 : Certified face19.2 face19.1 11 173 32768 :=
  ⟨(.split (.split (.split (.box 81 1377 262144) (.box 81 1379 262144) (.box 83 1377 262144) (.box 83 1379 262144)) (.split (.box 81 1381 262144) (.box 81 1383 262144) (.box 83 1381 262144) (.box 83 1383 262144)) (.box 43 689 131072) (.box 43 691 131072)) (.split (.box 41 693 131072) (.box 41 695 131072) (.box 43 693 131072) (.box 43 695 131072)) (.box 23 345 65536) (.box 23 347 65536)),by decide +kernel⟩

private theorem cover19p255 : Certified face19.2 face19.1 11 175 32768 :=
  ⟨(.split (.split (.box 41 697 131072) (.box 41 699 131072) (.box 43 697 131072) (.box 43 699 131072)) (.split (.box 41 701 131072) (.box 41 703 131072) (.box 43 701 131072) (.box 43 703 131072)) (.split (.box 45 697 131072) (.box 45 699 131072) (.box 47 697 131072) (.box 47 699 131072)) (.split (.box 45 701 131072) (.box 45 703 131072) (.box 47 701 131072) (.box 47 703 131072))),by decide +kernel⟩

private theorem cover19d251 : Certified face19.2 face19.1 5 87 16384 :=
  merge 5 87 16384 cover19p252 cover19p253 cover19p254 cover19p255

private theorem cover19p256 : Certified face19.2 face19.1 7 85 16384 :=
  ⟨(.split (.box 13 169 32768) (.box 13 171 32768) (.box 15 169 32768) (.box 15 171 32768)),by decide +kernel⟩

private theorem cover19p257 : Certified face19.2 face19.1 7 87 16384 :=
  ⟨(.split (.box 13 173 32768) (.split (.box 25 349 65536) (.box 25 351 65536) (.box 27 349 65536) (.box 27 351 65536)) (.box 15 173 32768) (.box 15 175 32768)),by decide +kernel⟩

private theorem cover19d237 : Certified face19.2 face19.1 3 43 8192 :=
  merge 3 43 8192 cover19d238 cover19d251 cover19p256 cover19p257

private theorem cover19d221 : Certified face19.2 face19.1 1 21 4096 :=
  merge 1 21 4096 cover19d222 cover19p227 cover19d228 cover19d237

private theorem cover19p259 : Certified face19.2 face19.1 1 45 8192 :=
  ⟨(.split (.box 1 89 16384) (.box 1 91 16384) (.box 3 89 16384) (.box 3 91 16384)),by decide +kernel⟩

private theorem cover19p260 : Certified face19.2 face19.1 1 47 8192 :=
  ⟨(.box 1 47 8192),by decide +kernel⟩

private theorem cover19p262 : Certified face19.2 face19.1 5 89 16384 :=
  ⟨(.split (.split (.box 17 353 65536) (.box 17 355 65536) (.box 19 353 65536) (.box 19 355 65536)) (.box 9 179 32768) (.split (.split (.box 41 705 131072) (.box 41 707 131072) (.box 43 705 131072) (.box 43 707 131072)) (.box 21 355 65536) (.split (.box 45 705 131072) (.box 45 707 131072) (.box 47 705 131072) (.box 47 707 131072)) (.split (.box 45 709 131072) (.box 45 711 131072) (.box 47 709 131072) (.box 47 711 131072))) (.split (.box 21 357 65536) (.box 21 359 65536) (.box 23 357 65536) (.box 23 359 65536))),by decide +kernel⟩

private theorem cover19p263 : Certified face19.2 face19.1 5 91 16384 :=
  ⟨(.split (.box 9 181 32768) (.box 9 183 32768) (.split (.box 21 361 65536) (.box 21 363 65536) (.box 23 361 65536) (.box 23 363 65536)) (.box 11 183 32768)),by decide +kernel⟩

private theorem cover19p264 : Certified face19.2 face19.1 7 89 16384 :=
  ⟨(.split (.split (.box 25 353 65536) (.box 25 355 65536) (.box 27 353 65536) (.box 27 355 65536)) (.split (.box 25 357 65536) (.box 25 359 65536) (.box 27 357 65536) (.box 27 359 65536)) (.box 15 177 32768) (.box 15 179 32768)),by decide +kernel⟩

private theorem cover19p265 : Certified face19.2 face19.1 7 91 16384 :=
  ⟨(.split (.split (.box 25 361 65536) (.box 25 363 65536) (.box 27 361 65536) (.box 27 363 65536)) (.split (.box 25 365 65536) (.box 25 367 65536) (.box 27 365 65536) (.box 27 367 65536)) (.box 15 181 32768) (.box 15 183 32768)),by decide +kernel⟩

private theorem cover19d261 : Certified face19.2 face19.1 3 45 8192 :=
  merge 3 45 8192 cover19p262 cover19p263 cover19p264 cover19p265

private theorem cover19p266 : Certified face19.2 face19.1 3 47 8192 :=
  ⟨(.split (.split (.box 9 185 32768) (.box 9 187 32768) (.box 11 185 32768) (.box 11 187 32768)) (.box 5 95 16384) (.split (.split (.box 25 369 65536) (.box 25 371 65536) (.box 27 369 65536) (.box 27 371 65536)) (.box 13 187 32768) (.split (.box 29 369 65536) (.box 29 371 65536) (.box 31 369 65536) (.box 31 371 65536)) (.split (.box 29 373 65536) (.box 29 375 65536) (.box 31 373 65536) (.box 31 375 65536))) (.split (.box 13 189 32768) (.box 13 191 32768) (.box 15 189 32768) (.box 15 191 32768))),by decide +kernel⟩

private theorem cover19d258 : Certified face19.2 face19.1 1 23 4096 :=
  merge 1 23 4096 cover19p259 cover19p260 cover19d261 cover19p266

private theorem cover19p267 : Certified face19.2 face19.1 3 21 4096 :=
  ⟨(.split (.box 5 41 8192) (.split (.box 9 85 16384) (.box 9 87 16384) (.box 11 85 16384) (.box 11 87 16384)) (.box 7 41 8192) (.box 7 43 8192)),by decide +kernel⟩

private theorem cover19p268 : Certified face19.2 face19.1 3 23 4096 :=
  ⟨(.split (.split (.box 9 89 16384) (.box 9 91 16384) (.box 11 89 16384) (.box 11 91 16384)) (.split (.split (.box 17 185 32768) (.box 17 187 32768) (.box 19 185 32768) (.box 19 187 32768)) (.split (.box 17 189 32768) (.box 17 191 32768) (.box 19 189 32768) (.box 19 191 32768)) (.box 11 93 16384) (.box 11 95 16384)) (.box 7 45 8192) (.box 7 47 8192)),by decide +kernel⟩

private theorem cover19d220 : Certified face19.2 face19.1 1 11 2048 :=
  merge 1 11 2048 cover19d221 cover19d258 cover19p267 cover19p268

private theorem cover19p269 : Certified face19.2 face19.1 3 9 2048 :=
  ⟨(.split (.box 5 17 4096) (.box 5 19 4096) (.box 7 17 4096) (.box 7 19 4096)),by decide +kernel⟩

private theorem cover19p270 : Certified face19.2 face19.1 3 11 2048 :=
  ⟨(.split (.box 5 21 4096) (.box 5 23 4096) (.box 7 21 4096) (.box 7 23 4096)),by decide +kernel⟩

private theorem cover19d206 : Certified face19.2 face19.1 1 5 1024 :=
  merge 1 5 1024 cover19d207 cover19d220 cover19p269 cover19p270

private theorem cover19p273 : Certified face19.2 face19.1 1 25 4096 :=
  ⟨(.split (.box 1 49 8192) (.box 1 51 8192) (.split (.box 5 97 16384) (.box 5 99 16384) (.split (.box 13 193 32768) (.box 13 195 32768) (.box 15 193 32768) (.box 15 195 32768)) (.split (.box 13 197 32768) (.box 13 199 32768) (.box 15 197 32768) (.box 15 199 32768))) (.split (.box 5 101 16384) (.box 5 103 16384) (.box 7 101 16384) (.box 7 103 16384))),by decide +kernel⟩

private theorem cover19p274 : Certified face19.2 face19.1 1 27 4096 :=
  ⟨(.split (.box 1 53 8192) (.box 1 55 8192) (.box 3 53 8192) (.box 3 55 8192)),by decide +kernel⟩

private theorem cover19p275 : Certified face19.2 face19.1 3 25 4096 :=
  ⟨(.split (.split (.split (.box 17 193 32768) (.box 17 195 32768) (.box 19 193 32768) (.box 19 195 32768)) (.split (.box 17 197 32768) (.box 17 199 32768) (.box 19 197 32768) (.box 19 199 32768)) (.box 11 97 16384) (.box 11 99 16384)) (.split (.split (.box 17 201 32768) (.box 17 203 32768) (.box 19 201 32768) (.box 19 203 32768)) (.box 9 103 16384) (.box 11 101 16384) (.box 11 103 16384)) (.box 7 49 8192) (.split (.box 13 101 16384) (.box 13 103 16384) (.box 15 101 16384) (.box 15 103 16384))),by decide +kernel⟩

private theorem cover19p276 : Certified face19.2 face19.1 3 27 4096 :=
  ⟨(.split (.split (.box 9 105 16384) (.box 9 107 16384) (.box 11 105 16384) (.box 11 107 16384)) (.split (.box 9 109 16384) (.box 9 111 16384) (.box 11 109 16384) (.box 11 111 16384)) (.split (.box 13 105 16384) (.box 13 107 16384) (.box 15 105 16384) (.box 15 107 16384)) (.split (.box 13 109 16384) (.box 13 111 16384) (.box 15 109 16384) (.box 15 111 16384))),by decide +kernel⟩

private theorem cover19d272 : Certified face19.2 face19.1 1 13 2048 :=
  merge 1 13 2048 cover19p273 cover19p274 cover19p275 cover19p276

private theorem cover19p277 : Certified face19.2 face19.1 1 15 2048 :=
  ⟨(.split (.split (.box 1 57 8192) (.box 1 59 8192) (.box 3 57 8192) (.box 3 59 8192)) (.box 1 31 4096) (.split (.box 5 57 8192) (.box 5 59 8192) (.split (.box 13 113 16384) (.box 13 115 16384) (.box 15 113 16384) (.box 15 115 16384)) (.split (.box 13 117 16384) (.box 13 119 16384) (.box 15 117 16384) (.box 15 119 16384))) (.split (.box 5 61 8192) (.box 5 63 8192) (.box 7 61 8192) (.box 7 63 8192))),by decide +kernel⟩

private theorem cover19p278 : Certified face19.2 face19.1 3 13 2048 :=
  ⟨(.split (.split (.box 9 49 8192) (.box 9 51 8192) (.box 11 49 8192) (.box 11 51 8192)) (.split (.box 9 53 8192) (.box 9 55 8192) (.box 11 53 8192) (.box 11 55 8192)) (.box 7 25 4096) (.box 7 27 4096)),by decide +kernel⟩

private theorem cover19p279 : Certified face19.2 face19.1 3 15 2048 :=
  ⟨(.split (.split (.box 9 57 8192) (.box 9 59 8192) (.box 11 57 8192) (.box 11 59 8192)) (.split (.box 9 61 8192) (.box 9 63 8192) (.box 11 61 8192) (.box 11 63 8192)) (.box 7 29 4096) (.box 7 31 4096)),by decide +kernel⟩

private theorem cover19d271 : Certified face19.2 face19.1 1 7 1024 :=
  merge 1 7 1024 cover19d272 cover19p277 cover19p278 cover19p279

private theorem cover19p280 : Certified face19.2 face19.1 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem cover19p281 : Certified face19.2 face19.1 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem cover19d205 : Certified face19.2 face19.1 1 3 512 :=
  merge 1 3 512 cover19d206 cover19d271 cover19p280 cover19p281

private theorem cover19p282 : Certified face19.2 face19.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover19p283 : Certified face19.2 face19.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover19d203 : Certified face19.2 face19.1 1 1 256 :=
  merge 1 1 256 cover19p204 cover19d205 cover19p282 cover19p283

private theorem cover19p286 : Certified face19.2 face19.1 1 9 1024 :=
  ⟨(.split (.split (.box 1 33 4096) (.box 1 35 4096) (.split (.box 5 65 8192) (.box 5 67 8192) (.box 7 65 8192) (.box 7 67 8192)) (.box 3 35 4096)) (.split (.box 1 37 4096) (.box 1 39 4096) (.box 3 37 4096) (.box 3 39 4096)) (.split (.split (.box 9 65 8192) (.box 9 67 8192) (.box 11 65 8192) (.box 11 67 8192)) (.split (.box 9 69 8192) (.box 9 71 8192) (.box 11 69 8192) (.box 11 71 8192)) (.box 7 33 4096) (.box 7 35 4096)) (.split (.split (.box 9 73 8192) (.box 9 75 8192) (.box 11 73 8192) (.box 11 75 8192)) (.box 5 39 4096) (.box 7 37 4096) (.box 7 39 4096))),by decide +kernel⟩

private theorem cover19p287 : Certified face19.2 face19.1 1 11 1024 :=
  ⟨(.split (.split (.box 1 41 4096) (.box 1 43 4096) (.box 3 41 4096) (.box 3 43 4096)) (.box 1 23 2048) (.split (.box 5 41 4096) (.box 5 43 4096) (.box 7 41 4096) (.box 7 43 4096)) (.split (.box 5 45 4096) (.box 5 47 4096) (.box 7 45 4096) (.box 7 47 4096))),by decide +kernel⟩

private theorem cover19p288 : Certified face19.2 face19.1 3 9 1024 :=
  ⟨(.split (.split (.box 9 33 4096) (.box 9 35 4096) (.box 11 33 4096) (.box 11 35 4096)) (.split (.box 9 37 4096) (.box 9 39 4096) (.box 11 37 4096) (.box 11 39 4096)) (.box 7 17 2048) (.box 7 19 2048)),by decide +kernel⟩

private theorem cover19p289 : Certified face19.2 face19.1 3 11 1024 :=
  ⟨(.split (.split (.box 9 41 4096) (.box 9 43 4096) (.box 11 41 4096) (.box 11 43 4096)) (.split (.box 9 45 4096) (.box 9 47 4096) (.box 11 45 4096) (.box 11 47 4096)) (.box 7 21 2048) (.box 7 23 2048)),by decide +kernel⟩

private theorem cover19d285 : Certified face19.2 face19.1 1 5 512 :=
  merge 1 5 512 cover19p286 cover19p287 cover19p288 cover19p289

private theorem cover19p290 : Certified face19.2 face19.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.split (.box 5 49 4096) (.box 5 51 4096) (.box 7 49 4096) (.box 7 51 4096)) (.split (.box 5 53 4096) (.box 5 55 4096) (.box 7 53 4096) (.box 7 55 4096))) (.split (.box 1 29 2048) (.box 1 31 2048) (.split (.box 5 57 4096) (.box 5 59 4096) (.box 7 57 4096) (.box 7 59 4096)) (.box 3 31 2048)) (.split (.split (.box 9 49 4096) (.box 9 51 4096) (.box 11 49 4096) (.box 11 51 4096)) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover19p291 : Certified face19.2 face19.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover19p292 : Certified face19.2 face19.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover19d284 : Certified face19.2 face19.1 1 3 256 :=
  merge 1 3 256 cover19d285 cover19p290 cover19p291 cover19p292

private theorem cover19p293 : Certified face19.2 face19.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover19p294 : Certified face19.2 face19.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover19d202 : Certified face19.2 face19.1 1 1 128 :=
  merge 1 1 128 cover19d203 cover19d284 cover19p293 cover19p294

private theorem cover19p297 : Certified face19.2 face19.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover19p298 : Certified face19.2 face19.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover19p299 : Certified face19.2 face19.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover19p300 : Certified face19.2 face19.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.split (.box 9 45 2048) (.box 9 47 2048) (.box 11 45 2048) (.box 11 47 2048)) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover19d296 : Certified face19.2 face19.1 1 5 256 :=
  merge 1 5 256 cover19p297 cover19p298 cover19p299 cover19p300

private theorem cover19p302 : Certified face19.2 face19.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover19p303 : Certified face19.2 face19.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover19p304 : Certified face19.2 face19.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover19p305 : Certified face19.2 face19.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover19d301 : Certified face19.2 face19.1 1 7 256 :=
  merge 1 7 256 cover19p302 cover19p303 cover19p304 cover19p305

private theorem cover19p306 : Certified face19.2 face19.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover19p307 : Certified face19.2 face19.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover19d295 : Certified face19.2 face19.1 1 3 128 :=
  merge 1 3 128 cover19d296 cover19d301 cover19p306 cover19p307

private theorem cover19p308 : Certified face19.2 face19.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover19p309 : Certified face19.2 face19.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover19d201 : Certified face19.2 face19.1 1 1 64 :=
  merge 1 1 64 cover19d202 cover19d295 cover19p308 cover19p309

private theorem cover19p310 : Certified face19.2 face19.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover19p311 : Certified face19.2 face19.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover19p312 : Certified face19.2 face19.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover19d200 : Certified face19.2 face19.1 1 1 32 :=
  merge 1 1 32 cover19d201 cover19p310 cover19p311 cover19p312

private theorem cover19p313 : Certified face19.2 face19.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover19p314 : Certified face19.2 face19.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover19p315 : Certified face19.2 face19.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover19d199 : Certified face19.2 face19.1 1 1 16 :=
  merge 1 1 16 cover19d200 cover19p313 cover19p314 cover19p315

private theorem cover19p316 : Certified face19.2 face19.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover19p317 : Certified face19.2 face19.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover19p318 : Certified face19.2 face19.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover19d198 : Certified face19.2 face19.1 1 1 8 :=
  merge 1 1 8 cover19d199 cover19p316 cover19p317 cover19p318

private theorem cover19p319 : Certified face19.2 face19.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover19p320 : Certified face19.2 face19.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover19p321 : Certified face19.2 face19.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover19d197 : Certified face19.2 face19.1 1 1 4 :=
  merge 1 1 4 cover19d198 cover19p319 cover19p320 cover19p321

private theorem cover19p322 : Certified face19.2 face19.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover19p323 : Certified face19.2 face19.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover19p324 : Certified face19.2 face19.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover19d196 : Certified face19.2 face19.1 1 1 2 :=
  merge 1 1 2 cover19d197 cover19p322 cover19p323 cover19p324

private theorem cover19d0 : Certified face19.2 face19.1 0 0 1 :=
  merge 0 0 1 cover19d1 cover19d90 cover19d179 cover19d196

theorem cover19 : Certified face19.2 face19.1 0 0 1 := cover19d0

end Page.Affine.Box
