module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover24p2 : Certified face24.2 face24.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover24p3 : Certified face24.2 face24.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover24p4 : Certified face24.2 face24.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover24p6 : Certified face24.2 face24.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover24p7 : Certified face24.2 face24.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover24p8 : Certified face24.2 face24.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover24p10 : Certified face24.2 face24.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover24p12 : Certified face24.2 face24.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.box (-13) (-7) 64) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover24p13 : Certified face24.2 face24.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover24p14 : Certified face24.2 face24.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover24p15 : Certified face24.2 face24.1 (-5) (-1) 32 :=
  ⟨(.split (.split (.box (-23) (-7) 128) (.split (.box (-47) (-11) 256) (.box (-47) (-9) 256) (.box (-45) (-11) 256) (.box (-45) (-9) 256)) (.box (-21) (-7) 128) (.split (.box (-43) (-11) 256) (.box (-43) (-9) 256) (.box (-41) (-11) 256) (.box (-41) (-9) 256))) (.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)) (.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))) (.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128))),by decide +kernel⟩

private theorem cover24d11 : Certified face24.2 face24.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover24p12 cover24p13 cover24p14 cover24p15

private theorem cover24p16 : Certified face24.2 face24.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover24p18 : Certified face24.2 face24.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover24p20 : Certified face24.2 face24.1 (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.box (-13) (-7) 128) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover24p21 : Certified face24.2 face24.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover24p22 : Certified face24.2 face24.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover24p24 : Certified face24.2 face24.1 (-11) (-3) 128 :=
  ⟨(.split (.box (-23) (-7) 256) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.box (-21) (-7) 256) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover24p25 : Certified face24.2 face24.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover24p26 : Certified face24.2 face24.1 (-9) (-3) 128 :=
  ⟨(.split (.box (-19) (-7) 256) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.box (-17) (-7) 256) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem cover24p27 : Certified face24.2 face24.1 (-9) (-1) 128 :=
  ⟨(.split (.split (.box (-39) (-7) 512) (.box (-39) (-5) 512) (.box (-37) (-7) 512) (.box (-37) (-5) 512)) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem cover24d23 : Certified face24.2 face24.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover24p24 cover24p25 cover24p26 cover24p27

private theorem cover24d19 : Certified face24.2 face24.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover24p20 cover24p21 cover24p22 cover24d23

private theorem cover24p28 : Certified face24.2 face24.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover24p30 : Certified face24.2 face24.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover24p32 : Certified face24.2 face24.1 (-7) (-3) 128 :=
  ⟨(.split (.box (-15) (-7) 256) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)) (.split (.box (-27) (-11) 512) (.box (-27) (-9) 512) (.box (-25) (-11) 512) (.box (-25) (-9) 512))),by decide +kernel⟩

private theorem cover24p33 : Certified face24.2 face24.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.split (.box (-59) (-15) 1024) (.box (-59) (-13) 1024) (.box (-57) (-15) 1024) (.box (-57) (-13) 1024)) (.box (-29) (-5) 512)) (.box (-15) (-1) 256) (.split (.split (.box (-55) (-15) 1024) (.box (-55) (-13) 1024) (.box (-53) (-15) 1024) (.box (-53) (-13) 1024)) (.box (-27) (-5) 512) (.split (.box (-51) (-15) 1024) (.box (-51) (-13) 1024) (.box (-49) (-15) 1024) (.box (-49) (-13) 1024)) (.split (.box (-51) (-11) 1024) (.box (-51) (-9) 1024) (.box (-49) (-11) 1024) (.box (-49) (-9) 1024))) (.split (.box (-27) (-3) 512) (.box (-27) (-1) 512) (.box (-25) (-3) 512) (.box (-25) (-1) 512))),by decide +kernel⟩

private theorem cover24p34 : Certified face24.2 face24.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.box (-23) (-9) 512) (.box (-21) (-11) 512) (.box (-21) (-9) 512)) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover24p36 : Certified face24.2 face24.1 (-11) (-3) 256 :=
  ⟨(.split (.split (.box (-47) (-15) 1024) (.box (-47) (-13) 1024) (.box (-45) (-15) 1024) (.box (-45) (-13) 1024)) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.split (.box (-43) (-15) 1024) (.box (-43) (-13) 1024) (.box (-41) (-15) 1024) (.box (-41) (-13) 1024)) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.split (.box (-83) (-23) 2048) (.box (-83) (-21) 2048) (.box (-81) (-23) 2048) (.box (-81) (-21) 2048)) (.split (.box (-83) (-19) 2048) (.box (-83) (-17) 2048) (.box (-81) (-19) 2048) (.box (-81) (-17) 2048)))),by decide +kernel⟩

private theorem cover24p37 : Certified face24.2 face24.1 (-11) (-1) 256 :=
  ⟨(.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)),by decide +kernel⟩

private theorem cover24p39 : Certified face24.2 face24.1 (-19) (-7) 512 :=
  ⟨(.split (.box (-39) (-15) 1024) (.box (-39) (-13) 1024) (.box (-37) (-15) 1024) (.box (-37) (-13) 1024)),by decide +kernel⟩

private theorem cover24p40 : Certified face24.2 face24.1 (-19) (-5) 512 :=
  ⟨(.split (.split (.box (-79) (-23) 2048) (.box (-79) (-21) 2048) (.box (-77) (-23) 2048) (.box (-77) (-21) 2048)) (.split (.box (-79) (-19) 2048) (.box (-79) (-17) 2048) (.box (-77) (-19) 2048) (.box (-77) (-17) 2048)) (.split (.box (-75) (-23) 2048) (.box (-75) (-21) 2048) (.box (-73) (-23) 2048) (.box (-73) (-21) 2048)) (.split (.box (-75) (-19) 2048) (.box (-75) (-17) 2048) (.box (-73) (-19) 2048) (.box (-73) (-17) 2048))),by decide +kernel⟩

private theorem cover24p41 : Certified face24.2 face24.1 (-17) (-7) 512 :=
  ⟨(.split (.box (-35) (-15) 1024) (.box (-35) (-13) 1024) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)),by decide +kernel⟩

private theorem cover24p43 : Certified face24.2 face24.1 (-35) (-11) 1024 :=
  ⟨(.split (.box (-71) (-23) 2048) (.box (-71) (-21) 2048) (.box (-69) (-23) 2048) (.box (-69) (-21) 2048)),by decide +kernel⟩

private theorem cover24p44 : Certified face24.2 face24.1 (-35) (-9) 1024 :=
  ⟨(.split (.split (.box (-143) (-39) 4096) (.box (-143) (-37) 4096) (.box (-141) (-39) 4096) (.box (-141) (-37) 4096)) (.split (.box (-143) (-35) 4096) (.box (-143) (-33) 4096) (.box (-141) (-35) 4096) (.box (-141) (-33) 4096)) (.split (.box (-139) (-39) 4096) (.box (-139) (-37) 4096) (.box (-137) (-39) 4096) (.box (-137) (-37) 4096)) (.split (.box (-139) (-35) 4096) (.box (-139) (-33) 4096) (.box (-137) (-35) 4096) (.box (-137) (-33) 4096))),by decide +kernel⟩

private theorem cover24p45 : Certified face24.2 face24.1 (-33) (-11) 1024 :=
  ⟨(.split (.box (-67) (-23) 2048) (.box (-67) (-21) 2048) (.box (-65) (-23) 2048) (.box (-65) (-21) 2048)),by decide +kernel⟩

private theorem cover24p46 : Certified face24.2 face24.1 (-33) (-9) 1024 :=
  ⟨(.split (.split (.box (-135) (-39) 4096) (.box (-135) (-37) 4096) (.box (-133) (-39) 4096) (.box (-133) (-37) 4096)) (.split (.box (-135) (-35) 4096) (.box (-135) (-33) 4096) (.box (-133) (-35) 4096) (.box (-133) (-33) 4096)) (.split (.box (-131) (-39) 4096) (.box (-131) (-37) 4096) (.box (-129) (-39) 4096) (.box (-129) (-37) 4096)) (.split (.box (-131) (-35) 4096) (.box (-131) (-33) 4096) (.box (-129) (-35) 4096) (.box (-129) (-33) 4096))),by decide +kernel⟩

private theorem cover24d42 : Certified face24.2 face24.1 (-17) (-5) 512 :=
  merge (-17) (-5) 512 cover24p43 cover24p44 cover24p45 cover24p46

private theorem cover24d38 : Certified face24.2 face24.1 (-9) (-3) 256 :=
  merge (-9) (-3) 256 cover24p39 cover24p40 cover24p41 cover24d42

private theorem cover24p47 : Certified face24.2 face24.1 (-9) (-1) 256 :=
  ⟨(.split (.split (.box (-39) (-7) 1024) (.box (-39) (-5) 1024) (.box (-37) (-7) 1024) (.box (-37) (-5) 1024)) (.box (-19) (-1) 512) (.split (.box (-35) (-7) 1024) (.box (-35) (-5) 1024) (.split (.box (-67) (-15) 2048) (.box (-67) (-13) 2048) (.box (-65) (-15) 2048) (.box (-65) (-13) 2048)) (.box (-33) (-5) 1024)) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover24d35 : Certified face24.2 face24.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover24p36 cover24p37 cover24d38 cover24p47

private theorem cover24d31 : Certified face24.2 face24.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover24p32 cover24p33 cover24p34 cover24d35

private theorem cover24p48 : Certified face24.2 face24.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover24p50 : Certified face24.2 face24.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover24p53 : Certified face24.2 face24.1 (-15) (-7) 512 :=
  ⟨(.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)),by decide +kernel⟩

private theorem cover24p54 : Certified face24.2 face24.1 (-15) (-5) 512 :=
  ⟨(.split (.split (.box (-63) (-23) 2048) (.box (-63) (-21) 2048) (.box (-61) (-23) 2048) (.box (-61) (-21) 2048)) (.split (.split (.box (-127) (-39) 4096) (.box (-127) (-37) 4096) (.box (-125) (-39) 4096) (.box (-125) (-37) 4096)) (.split (.box (-127) (-35) 4096) (.box (-127) (-33) 4096) (.box (-125) (-35) 4096) (.box (-125) (-33) 4096)) (.split (.box (-123) (-39) 4096) (.box (-123) (-37) 4096) (.box (-121) (-39) 4096) (.box (-121) (-37) 4096)) (.split (.box (-123) (-35) 4096) (.box (-123) (-33) 4096) (.box (-121) (-35) 4096) (.box (-121) (-33) 4096))) (.box (-29) (-11) 1024) (.split (.box (-59) (-19) 2048) (.box (-59) (-17) 2048) (.box (-57) (-19) 2048) (.box (-57) (-17) 2048))),by decide +kernel⟩

private theorem cover24p55 : Certified face24.2 face24.1 (-13) (-7) 512 :=
  ⟨(.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)),by decide +kernel⟩

private theorem cover24p56 : Certified face24.2 face24.1 (-13) (-5) 512 :=
  ⟨(.split (.box (-27) (-11) 1024) (.split (.box (-55) (-19) 2048) (.box (-55) (-17) 2048) (.box (-53) (-19) 2048) (.box (-53) (-17) 2048)) (.box (-25) (-11) 1024) (.split (.box (-51) (-19) 2048) (.box (-51) (-17) 2048) (.box (-49) (-19) 2048) (.box (-49) (-17) 2048))),by decide +kernel⟩

private theorem cover24d52 : Certified face24.2 face24.1 (-7) (-3) 256 :=
  merge (-7) (-3) 256 cover24p53 cover24p54 cover24p55 cover24p56

private theorem cover24p57 : Certified face24.2 face24.1 (-7) (-1) 256 :=
  ⟨(.split (.split (.split (.box (-63) (-15) 2048) (.box (-63) (-13) 2048) (.box (-61) (-15) 2048) (.box (-61) (-13) 2048)) (.box (-31) (-5) 1024) (.split (.box (-59) (-15) 2048) (.box (-59) (-13) 2048) (.box (-57) (-15) 2048) (.box (-57) (-13) 2048)) (.box (-29) (-5) 1024)) (.box (-15) (-1) 512) (.split (.split (.box (-55) (-15) 2048) (.box (-55) (-13) 2048) (.box (-53) (-15) 2048) (.box (-53) (-13) 2048)) (.box (-27) (-5) 1024) (.split (.box (-51) (-15) 2048) (.box (-51) (-13) 2048) (.box (-49) (-15) 2048) (.box (-49) (-13) 2048)) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover24p58 : Certified face24.2 face24.1 (-5) (-3) 256 :=
  ⟨(.split (.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)) (.split (.box (-23) (-11) 1024) (.split (.box (-47) (-19) 2048) (.box (-47) (-17) 2048) (.box (-45) (-19) 2048) (.box (-45) (-17) 2048)) (.box (-21) (-11) 1024) (.box (-21) (-9) 1024)) (.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)) (.split (.box (-19) (-11) 1024) (.box (-19) (-9) 1024) (.box (-17) (-11) 1024) (.box (-17) (-9) 1024))),by decide +kernel⟩

private theorem cover24p59 : Certified face24.2 face24.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.box (-17) (-7) 1024) (.box (-17) (-5) 1024)) (.box (-9) (-1) 512)),by decide +kernel⟩

private theorem cover24d51 : Certified face24.2 face24.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover24d52 cover24p57 cover24p58 cover24p59

private theorem cover24p60 : Certified face24.2 face24.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover24p62 : Certified face24.2 face24.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.box (-15) (-9) 1024) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover24p63 : Certified face24.2 face24.1 (-3) (-1) 256 :=
  ⟨(.split (.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)) (.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem cover24p64 : Certified face24.2 face24.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover24p66 : Certified face24.2 face24.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover24p67 : Certified face24.2 face24.1 (-3) (-1) 512 :=
  ⟨(.split (.split (.box (-15) (-7) 2048) (.box (-15) (-5) 2048) (.box (-13) (-7) 2048) (.box (-13) (-5) 2048)) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.box (-19) (-9) 4096) (.box (-17) (-11) 4096) (.box (-17) (-9) 4096))) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.box (-9) (-3) 2048) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover24p68 : Certified face24.2 face24.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover24p70 : Certified face24.2 face24.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.split (.box (-31) (-19) 8192) (.box (-31) (-17) 8192) (.box (-29) (-19) 8192) (.box (-29) (-17) 8192)) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover24p72 : Certified face24.2 face24.1 (-7) (-3) 2048 :=
  ⟨(.split (.box (-15) (-7) 4096) (.box (-15) (-5) 4096) (.split (.box (-27) (-15) 8192) (.box (-27) (-13) 8192) (.box (-25) (-15) 8192) (.split (.box (-51) (-27) 16384) (.box (-51) (-25) 16384) (.box (-49) (-27) 16384) (.box (-49) (-25) 16384))) (.split (.box (-27) (-11) 8192) (.box (-27) (-9) 8192) (.box (-25) (-11) 8192) (.box (-25) (-9) 8192))),by decide +kernel⟩

private theorem cover24p73 : Certified face24.2 face24.1 (-7) (-1) 2048 :=
  ⟨(.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)),by decide +kernel⟩

private theorem cover24p74 : Certified face24.2 face24.1 (-5) (-3) 2048 :=
  ⟨(.split (.box (-11) (-7) 4096) (.split (.box (-23) (-11) 8192) (.box (-23) (-9) 8192) (.box (-21) (-11) 8192) (.box (-21) (-9) 8192)) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)),by decide +kernel⟩

private theorem cover24p75 : Certified face24.2 face24.1 (-5) (-1) 2048 :=
  ⟨(.split (.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.box (-21) (-7) 8192) (.box (-21) (-5) 8192)) (.box (-11) (-1) 4096) (.split (.box (-19) (-7) 8192) (.box (-19) (-5) 8192) (.box (-17) (-7) 8192) (.box (-17) (-5) 8192)) (.split (.box (-19) (-3) 8192) (.box (-19) (-1) 8192) (.box (-17) (-3) 8192) (.box (-17) (-1) 8192))),by decide +kernel⟩

private theorem cover24d71 : Certified face24.2 face24.1 (-3) (-1) 1024 :=
  merge (-3) (-1) 1024 cover24p72 cover24p73 cover24p74 cover24p75

private theorem cover24p76 : Certified face24.2 face24.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover24p77 : Certified face24.2 face24.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover24d69 : Certified face24.2 face24.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover24p70 cover24d71 cover24p76 cover24p77

private theorem cover24d65 : Certified face24.2 face24.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover24p66 cover24p67 cover24p68 cover24d69

private theorem cover24d61 : Certified face24.2 face24.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover24p62 cover24p63 cover24p64 cover24d65

private theorem cover24d49 : Certified face24.2 face24.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover24p50 cover24d51 cover24p60 cover24d61

private theorem cover24d29 : Certified face24.2 face24.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover24p30 cover24d31 cover24p48 cover24d49

private theorem cover24d17 : Certified face24.2 face24.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover24p18 cover24d19 cover24p28 cover24d29

private theorem cover24d9 : Certified face24.2 face24.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover24p10 cover24d11 cover24p16 cover24d17

private theorem cover24d5 : Certified face24.2 face24.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover24p6 cover24p7 cover24p8 cover24d9

private theorem cover24d1 : Certified face24.2 face24.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover24p2 cover24p3 cover24p4 cover24d5

private theorem cover24p79 : Certified face24.2 face24.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover24p80 : Certified face24.2 face24.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover24p82 : Certified face24.2 face24.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.box (-5) 1 16) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover24p83 : Certified face24.2 face24.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover24p85 : Certified face24.2 face24.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.box (-11) 1 64) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover24p86 : Certified face24.2 face24.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover24p88 : Certified face24.2 face24.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.box (-11) 1 128) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover24p89 : Certified face24.2 face24.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover24p91 : Certified face24.2 face24.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)) (.split (.box (-11) 1 256) (.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.box (-17) 3 512)) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))) (.split (.split (.box (-23) 9 512) (.box (-23) 11 512) (.box (-21) 9 512) (.box (-21) 11 512)) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.box (-9) 7 256))),by decide +kernel⟩

private theorem cover24p92 : Certified face24.2 face24.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover24p94 : Certified face24.2 face24.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.split (.box (-15) 5 512) (.box (-15) 7 512) (.box (-13) 5 512) (.box (-13) 7 512)) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.split (.box (-19) 5 1024) (.box (-19) 7 1024) (.box (-17) 5 1024) (.box (-17) 7 1024))) (.split (.split (.box (-23) 9 1024) (.box (-23) 11 1024) (.box (-21) 9 1024) (.box (-21) 11 1024)) (.split (.box (-23) 13 1024) (.box (-23) 15 1024) (.box (-21) 13 1024) (.box (-21) 15 1024)) (.split (.box (-19) 9 1024) (.box (-19) 11 1024) (.box (-17) 9 1024) (.box (-17) 11 1024)) (.split (.box (-19) 13 1024) (.box (-19) 15 1024) (.box (-17) 13 1024) (.box (-17) 15 1024)))),by decide +kernel⟩

private theorem cover24p95 : Certified face24.2 face24.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover24p97 : Certified face24.2 face24.1 (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.split (.box (-15) 5 1024) (.split (.box (-31) 13 2048) (.box (-31) 15 2048) (.box (-29) 13 2048) (.box (-29) 15 2048)) (.box (-13) 5 1024) (.split (.box (-27) 13 2048) (.split (.box (-55) 29 4096) (.box (-55) 31 4096) (.box (-53) 29 4096) (.box (-53) 31 4096)) (.box (-25) 13 2048) (.split (.box (-51) 29 4096) (.box (-51) 31 4096) (.box (-49) 29 4096) (.box (-49) 31 4096)))) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.split (.box (-23) 13 2048) (.box (-23) 15 2048) (.box (-21) 13 2048) (.box (-21) 15 2048)) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover24p100 : Certified face24.2 face24.1 (-15) 9 1024 :=
  ⟨(.split (.box (-31) 17 2048) (.box (-31) 19 2048) (.box (-29) 17 2048) (.split (.box (-59) 37 4096) (.box (-59) 39 4096) (.box (-57) 37 4096) (.box (-57) 39 4096))),by decide +kernel⟩

private theorem cover24p101 : Certified face24.2 face24.1 (-15) 11 1024 :=
  ⟨(.split (.box (-31) 21 2048) (.box (-31) 23 2048) (.box (-29) 21 2048) (.box (-29) 23 2048)),by decide +kernel⟩

private theorem cover24p103 : Certified face24.2 face24.1 (-27) 17 2048 :=
  ⟨(.split (.box (-55) 33 4096) (.box (-55) 35 4096) (.split (.box (-107) 65 8192) (.box (-107) 67 8192) (.box (-105) 65 8192) (.split (.box (-211) 133 16384) (.box (-211) 135 16384) (.box (-209) 133 16384) (.split (.box (-419) 269 32768) (.box (-419) 271 32768) (.box (-417) 269 32768) (.box (-417) 271 32768)))) (.split (.box (-107) 69 8192) (.box (-107) 71 8192) (.split (.box (-211) 137 16384) (.box (-211) 139 16384) (.split (.box (-419) 273 32768) (.box (-419) 275 32768) (.box (-417) 273 32768) (.box (-417) 275 32768)) (.box (-209) 139 16384)) (.box (-105) 71 8192))),by decide +kernel⟩

private theorem cover24p104 : Certified face24.2 face24.1 (-27) 19 2048 :=
  ⟨(.split (.box (-55) 37 4096) (.box (-55) 39 4096) (.box (-53) 37 4096) (.box (-53) 39 4096)),by decide +kernel⟩

private theorem cover24p105 : Certified face24.2 face24.1 (-25) 17 2048 :=
  ⟨(.split (.split (.box (-103) 65 8192) (.split (.box (-207) 133 16384) (.split (.box (-415) 269 32768) (.box (-415) 271 32768) (.box (-413) 269 32768) (.box (-413) 271 32768)) (.box (-205) 133 16384) (.box (-205) 135 16384)) (.box (-101) 65 8192) (.box (-101) 67 8192)) (.split (.split (.split (.box (-415) 273 32768) (.box (-415) 275 32768) (.box (-413) 273 32768) (.box (-413) 275 32768)) (.box (-207) 139 16384) (.box (-205) 137 16384) (.box (-205) 139 16384)) (.box (-103) 71 8192) (.box (-101) 69 8192) (.box (-101) 71 8192)) (.box (-49) 33 4096) (.box (-49) 35 4096)),by decide +kernel⟩

private theorem cover24p106 : Certified face24.2 face24.1 (-25) 19 2048 :=
  ⟨(.split (.box (-51) 37 4096) (.box (-51) 39 4096) (.box (-49) 37 4096) (.box (-49) 39 4096)),by decide +kernel⟩

private theorem cover24d102 : Certified face24.2 face24.1 (-13) 9 1024 :=
  merge (-13) 9 1024 cover24p103 cover24p104 cover24p105 cover24p106

private theorem cover24p107 : Certified face24.2 face24.1 (-13) 11 1024 :=
  ⟨(.split (.box (-27) 21 2048) (.box (-27) 23 2048) (.box (-25) 21 2048) (.box (-25) 23 2048)),by decide +kernel⟩

private theorem cover24d99 : Certified face24.2 face24.1 (-7) 5 512 :=
  merge (-7) 5 512 cover24p100 cover24p101 cover24d102 cover24p107

private theorem cover24p108 : Certified face24.2 face24.1 (-7) 7 512 :=
  ⟨(.split (.box (-15) 13 1024) (.box (-15) 15 1024) (.box (-13) 13 1024) (.box (-13) 15 1024)),by decide +kernel⟩

private theorem cover24p109 : Certified face24.2 face24.1 (-5) 5 512 :=
  ⟨(.split (.split (.box (-23) 17 2048) (.box (-23) 19 2048) (.box (-21) 17 2048) (.box (-21) 19 2048)) (.box (-11) 11 1024) (.box (-9) 9 1024) (.box (-9) 11 1024)),by decide +kernel⟩

private theorem cover24p110 : Certified face24.2 face24.1 (-5) 7 512 :=
  ⟨(.split (.box (-11) 13 1024) (.box (-11) 15 1024) (.box (-9) 13 1024) (.box (-9) 15 1024)),by decide +kernel⟩

private theorem cover24d98 : Certified face24.2 face24.1 (-3) 3 256 :=
  merge (-3) 3 256 cover24d99 cover24p108 cover24p109 cover24p110

private theorem cover24p112 : Certified face24.2 face24.1 (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem cover24p113 : Certified face24.2 face24.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover24p115 : Certified face24.2 face24.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.split (.box (-19) 1 8192) (.box (-19) 3 8192) (.box (-17) 1 8192) (.box (-17) 3 8192)) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem cover24p116 : Certified face24.2 face24.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover24p117 : Certified face24.2 face24.1 (-1) 1 1024 :=
  ⟨(.split (.split (.split (.box (-15) 1 8192) (.box (-15) 3 8192) (.box (-13) 1 8192) (.box (-13) 3 8192)) (.split (.box (-15) 5 8192) (.box (-15) 7 8192) (.box (-13) 5 8192) (.box (-13) 7 8192)) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.split (.box (-11) 9 8192) (.box (-11) 11 8192) (.box (-9) 9 8192) (.box (-9) 11 8192)) (.split (.box (-11) 13 8192) (.box (-11) 15 8192) (.box (-9) 13 8192) (.box (-9) 15 8192))) (.split (.box (-3) 1 4096) (.box (-3) 3 4096) (.box (-1) 1 4096) (.box (-1) 3 4096)) (.split (.box (-3) 5 4096) (.box (-3) 7 4096) (.box (-1) 5 4096) (.box (-1) 7 4096))),by decide +kernel⟩

private theorem cover24p118 : Certified face24.2 face24.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.box (-3) 7 2048) (.split (.box (-3) 9 4096) (.box (-3) 11 4096) (.box (-1) 9 4096) (.box (-1) 11 4096)) (.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.box (-1) 13 4096) (.box (-1) 15 4096))),by decide +kernel⟩

private theorem cover24d114 : Certified face24.2 face24.1 (-1) 1 512 :=
  merge (-1) 1 512 cover24p115 cover24p116 cover24p117 cover24p118

private theorem cover24p119 : Certified face24.2 face24.1 (-1) 3 512 :=
  ⟨(.split (.box (-3) 5 1024) (.box (-3) 7 1024) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover24d111 : Certified face24.2 face24.1 (-1) 1 256 :=
  merge (-1) 1 256 cover24p112 cover24p113 cover24d114 cover24p119

private theorem cover24p120 : Certified face24.2 face24.1 (-1) 3 256 :=
  ⟨(.split (.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)) (.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover24d96 : Certified face24.2 face24.1 (-1) 1 128 :=
  merge (-1) 1 128 cover24p97 cover24d98 cover24d111 cover24p120

private theorem cover24p122 : Certified face24.2 face24.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover24p123 : Certified face24.2 face24.1 (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem cover24p124 : Certified face24.2 face24.1 (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.split (.box (-3) 37 2048) (.box (-3) 39 2048) (.box (-1) 37 2048) (.box (-1) 39 2048))) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover24p125 : Certified face24.2 face24.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover24d121 : Certified face24.2 face24.1 (-1) 3 128 :=
  merge (-1) 3 128 cover24p122 cover24p123 cover24p124 cover24p125

private theorem cover24d93 : Certified face24.2 face24.1 (-1) 1 64 :=
  merge (-1) 1 64 cover24p94 cover24p95 cover24d96 cover24d121

private theorem cover24p126 : Certified face24.2 face24.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover24d90 : Certified face24.2 face24.1 (-1) 1 32 :=
  merge (-1) 1 32 cover24p91 cover24p92 cover24d93 cover24p126

private theorem cover24p127 : Certified face24.2 face24.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover24d87 : Certified face24.2 face24.1 (-1) 1 16 :=
  merge (-1) 1 16 cover24p88 cover24p89 cover24d90 cover24p127

private theorem cover24p128 : Certified face24.2 face24.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover24d84 : Certified face24.2 face24.1 (-1) 1 8 :=
  merge (-1) 1 8 cover24p85 cover24p86 cover24d87 cover24p128

private theorem cover24p129 : Certified face24.2 face24.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover24d81 : Certified face24.2 face24.1 (-1) 1 4 :=
  merge (-1) 1 4 cover24p82 cover24p83 cover24d84 cover24p129

private theorem cover24p130 : Certified face24.2 face24.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover24d78 : Certified face24.2 face24.1 (-1) 1 2 :=
  merge (-1) 1 2 cover24p79 cover24p80 cover24d81 cover24p130

private theorem cover24p132 : Certified face24.2 face24.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover24p134 : Certified face24.2 face24.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover24p136 : Certified face24.2 face24.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover24p138 : Certified face24.2 face24.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover24p139 : Certified face24.2 face24.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover24p140 : Certified face24.2 face24.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover24p141 : Certified face24.2 face24.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover24d137 : Certified face24.2 face24.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover24p138 cover24p139 cover24p140 cover24p141

private theorem cover24p142 : Certified face24.2 face24.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover24p143 : Certified face24.2 face24.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover24d135 : Certified face24.2 face24.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover24p136 cover24d137 cover24p142 cover24p143

private theorem cover24p144 : Certified face24.2 face24.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover24p145 : Certified face24.2 face24.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover24d133 : Certified face24.2 face24.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover24p134 cover24d135 cover24p144 cover24p145

private theorem cover24p146 : Certified face24.2 face24.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover24p147 : Certified face24.2 face24.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover24d131 : Certified face24.2 face24.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover24p132 cover24d133 cover24p146 cover24p147

private theorem cover24p156 : Certified face24.2 face24.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)) (.split (.box 1 13 4096) (.box 1 15 4096) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover24p158 : Certified face24.2 face24.1 1 5 1024 :=
  ⟨(.split (.split (.box 1 17 4096) (.box 1 19 4096) (.box 3 17 4096) (.box 3 19 4096)) (.split (.box 1 21 4096) (.box 1 23 4096) (.box 3 21 4096) (.box 3 23 4096)) (.box 3 9 2048) (.split (.box 5 21 4096) (.box 5 23 4096) (.box 7 21 4096) (.box 7 23 4096))),by decide +kernel⟩

private theorem cover24p159 : Certified face24.2 face24.1 1 7 1024 :=
  ⟨(.split (.split (.box 1 25 4096) (.box 1 27 4096) (.box 3 25 4096) (.box 3 27 4096)) (.split (.box 1 29 4096) (.box 1 31 4096) (.box 3 29 4096) (.box 3 31 4096)) (.split (.box 5 25 4096) (.box 5 27 4096) (.box 7 25 4096) (.box 7 27 4096)) (.split (.box 5 29 4096) (.box 5 31 4096) (.box 7 29 4096) (.box 7 31 4096))),by decide +kernel⟩

private theorem cover24p160 : Certified face24.2 face24.1 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem cover24p161 : Certified face24.2 face24.1 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem cover24d157 : Certified face24.2 face24.1 1 3 512 :=
  merge 1 3 512 cover24p158 cover24p159 cover24p160 cover24p161

private theorem cover24p162 : Certified face24.2 face24.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover24p163 : Certified face24.2 face24.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover24d155 : Certified face24.2 face24.1 1 1 256 :=
  merge 1 1 256 cover24p156 cover24d157 cover24p162 cover24p163

private theorem cover24p165 : Certified face24.2 face24.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.split (.box 5 33 4096) (.box 5 35 4096) (.box 7 33 4096) (.box 7 35 4096)) (.split (.box 5 37 4096) (.box 5 39 4096) (.box 7 37 4096) (.box 7 39 4096))) (.split (.box 1 21 2048) (.box 1 23 2048) (.split (.box 5 41 4096) (.box 5 43 4096) (.box 7 41 4096) (.box 7 43 4096)) (.split (.box 5 45 4096) (.box 5 47 4096) (.box 7 45 4096) (.box 7 47 4096))) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover24p166 : Certified face24.2 face24.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover24p167 : Certified face24.2 face24.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover24p168 : Certified face24.2 face24.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover24d164 : Certified face24.2 face24.1 1 3 256 :=
  merge 1 3 256 cover24p165 cover24p166 cover24p167 cover24p168

private theorem cover24p169 : Certified face24.2 face24.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover24p170 : Certified face24.2 face24.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover24d154 : Certified face24.2 face24.1 1 1 128 :=
  merge 1 1 128 cover24d155 cover24d164 cover24p169 cover24p170

private theorem cover24p173 : Certified face24.2 face24.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover24p174 : Certified face24.2 face24.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover24p175 : Certified face24.2 face24.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover24p176 : Certified face24.2 face24.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover24d172 : Certified face24.2 face24.1 1 5 256 :=
  merge 1 5 256 cover24p173 cover24p174 cover24p175 cover24p176

private theorem cover24p178 : Certified face24.2 face24.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover24p179 : Certified face24.2 face24.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover24p180 : Certified face24.2 face24.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover24p181 : Certified face24.2 face24.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover24d177 : Certified face24.2 face24.1 1 7 256 :=
  merge 1 7 256 cover24p178 cover24p179 cover24p180 cover24p181

private theorem cover24p182 : Certified face24.2 face24.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover24p183 : Certified face24.2 face24.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover24d171 : Certified face24.2 face24.1 1 3 128 :=
  merge 1 3 128 cover24d172 cover24d177 cover24p182 cover24p183

private theorem cover24p184 : Certified face24.2 face24.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover24p185 : Certified face24.2 face24.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover24d153 : Certified face24.2 face24.1 1 1 64 :=
  merge 1 1 64 cover24d154 cover24d171 cover24p184 cover24p185

private theorem cover24p186 : Certified face24.2 face24.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover24p187 : Certified face24.2 face24.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover24p188 : Certified face24.2 face24.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover24d152 : Certified face24.2 face24.1 1 1 32 :=
  merge 1 1 32 cover24d153 cover24p186 cover24p187 cover24p188

private theorem cover24p189 : Certified face24.2 face24.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover24p190 : Certified face24.2 face24.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover24p191 : Certified face24.2 face24.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover24d151 : Certified face24.2 face24.1 1 1 16 :=
  merge 1 1 16 cover24d152 cover24p189 cover24p190 cover24p191

private theorem cover24p192 : Certified face24.2 face24.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover24p193 : Certified face24.2 face24.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover24p194 : Certified face24.2 face24.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover24d150 : Certified face24.2 face24.1 1 1 8 :=
  merge 1 1 8 cover24d151 cover24p192 cover24p193 cover24p194

private theorem cover24p195 : Certified face24.2 face24.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover24p196 : Certified face24.2 face24.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover24p197 : Certified face24.2 face24.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover24d149 : Certified face24.2 face24.1 1 1 4 :=
  merge 1 1 4 cover24d150 cover24p195 cover24p196 cover24p197

private theorem cover24p198 : Certified face24.2 face24.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover24p199 : Certified face24.2 face24.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover24p200 : Certified face24.2 face24.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover24d148 : Certified face24.2 face24.1 1 1 2 :=
  merge 1 1 2 cover24d149 cover24p198 cover24p199 cover24p200

private theorem cover24d0 : Certified face24.2 face24.1 0 0 1 :=
  merge 0 0 1 cover24d1 cover24d78 cover24d131 cover24d148

theorem cover24 : Certified face24.2 face24.1 0 0 1 := cover24d0

end Page.Affine.Box
