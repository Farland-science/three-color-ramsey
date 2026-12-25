module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover04p2 : Certified face04.2 face04.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover04p3 : Certified face04.2 face04.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover04p4 : Certified face04.2 face04.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover04p6 : Certified face04.2 face04.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover04p7 : Certified face04.2 face04.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover04p8 : Certified face04.2 face04.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover04p10 : Certified face04.2 face04.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover04p12 : Certified face04.2 face04.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.split (.box (-27) (-15) 128) (.box (-27) (-13) 128) (.box (-25) (-15) 128) (.box (-25) (-13) 128)) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover04p13 : Certified face04.2 face04.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover04p14 : Certified face04.2 face04.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover04p15 : Certified face04.2 face04.1 (-5) (-1) 32 :=
  ⟨(.split (.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.split (.box (-43) (-11) 256) (.box (-43) (-9) 256) (.box (-41) (-11) 256) (.box (-41) (-9) 256))) (.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)) (.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))) (.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.box (-17) (-3) 128) (.box (-17) (-1) 128))),by decide +kernel⟩

private theorem cover04d11 : Certified face04.2 face04.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover04p12 cover04p13 cover04p14 cover04p15

private theorem cover04p16 : Certified face04.2 face04.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover04p18 : Certified face04.2 face04.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover04p20 : Certified face04.2 face04.1 (-7) (-3) 64 :=
  ⟨(.split (.split (.box (-31) (-15) 256) (.box (-31) (-13) 256) (.box (-29) (-15) 256) (.box (-29) (-13) 256)) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover04p21 : Certified face04.2 face04.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.split (.box (-51) (-15) 512) (.box (-51) (-13) 512) (.box (-49) (-15) 512) (.box (-49) (-13) 512)) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover04p22 : Certified face04.2 face04.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover04p24 : Certified face04.2 face04.1 (-11) (-3) 128 :=
  ⟨(.split (.split (.box (-47) (-15) 512) (.box (-47) (-13) 512) (.box (-45) (-15) 512) (.box (-45) (-13) 512)) (.box (-23) (-5) 256) (.split (.box (-43) (-15) 512) (.box (-43) (-13) 512) (.box (-41) (-15) 512) (.box (-41) (-13) 512)) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover04p25 : Certified face04.2 face04.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover04p26 : Certified face04.2 face04.1 (-9) (-3) 128 :=
  ⟨(.split (.split (.box (-39) (-15) 512) (.box (-39) (-13) 512) (.box (-37) (-15) 512) (.box (-37) (-13) 512)) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.split (.box (-35) (-15) 512) (.box (-35) (-13) 512) (.box (-33) (-15) 512) (.box (-33) (-13) 512)) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem cover04p27 : Certified face04.2 face04.1 (-9) (-1) 128 :=
  ⟨(.split (.split (.box (-39) (-7) 512) (.box (-39) (-5) 512) (.box (-37) (-7) 512) (.box (-37) (-5) 512)) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem cover04d23 : Certified face04.2 face04.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover04p24 cover04p25 cover04p26 cover04p27

private theorem cover04d19 : Certified face04.2 face04.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover04p20 cover04p21 cover04p22 cover04d23

private theorem cover04p28 : Certified face04.2 face04.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover04p30 : Certified face04.2 face04.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover04p32 : Certified face04.2 face04.1 (-7) (-3) 128 :=
  ⟨(.split (.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)) (.split (.box (-31) (-11) 512) (.split (.box (-63) (-19) 1024) (.box (-63) (-17) 1024) (.box (-61) (-19) 1024) (.box (-61) (-17) 1024)) (.box (-29) (-11) 512) (.split (.box (-59) (-19) 1024) (.box (-59) (-17) 1024) (.box (-57) (-19) 1024) (.box (-57) (-17) 1024))) (.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)) (.split (.box (-27) (-11) 512) (.split (.box (-55) (-19) 1024) (.box (-55) (-17) 1024) (.box (-53) (-19) 1024) (.box (-53) (-17) 1024)) (.box (-25) (-11) 512) (.split (.box (-51) (-19) 1024) (.box (-51) (-17) 1024) (.box (-49) (-19) 1024) (.box (-49) (-17) 1024)))),by decide +kernel⟩

private theorem cover04p33 : Certified face04.2 face04.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.box (-15) (-1) 256) (.split (.split (.box (-55) (-15) 1024) (.box (-55) (-13) 1024) (.box (-53) (-15) 1024) (.box (-53) (-13) 1024)) (.box (-27) (-5) 512) (.split (.box (-51) (-15) 1024) (.box (-51) (-13) 1024) (.box (-49) (-15) 1024) (.box (-49) (-13) 1024)) (.split (.box (-51) (-11) 1024) (.box (-51) (-9) 1024) (.box (-49) (-11) 1024) (.box (-49) (-9) 1024))) (.box (-13) (-1) 256)),by decide +kernel⟩

private theorem cover04p34 : Certified face04.2 face04.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.split (.box (-47) (-19) 1024) (.box (-47) (-17) 1024) (.box (-45) (-19) 1024) (.box (-45) (-17) 1024)) (.box (-21) (-11) 512) (.box (-21) (-9) 512)) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover04p36 : Certified face04.2 face04.1 (-11) (-3) 256 :=
  ⟨(.split (.split (.box (-47) (-15) 1024) (.box (-47) (-13) 1024) (.box (-45) (-15) 1024) (.split (.box (-91) (-27) 2048) (.box (-91) (-25) 2048) (.box (-89) (-27) 2048) (.box (-89) (-25) 2048))) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.split (.box (-43) (-15) 1024) (.split (.box (-87) (-27) 2048) (.box (-87) (-25) 2048) (.box (-85) (-27) 2048) (.box (-85) (-25) 2048)) (.box (-41) (-15) 1024) (.split (.box (-83) (-27) 2048) (.box (-83) (-25) 2048) (.box (-81) (-27) 2048) (.box (-81) (-25) 2048))) (.split (.split (.box (-87) (-23) 2048) (.box (-87) (-21) 2048) (.box (-85) (-23) 2048) (.box (-85) (-21) 2048)) (.box (-43) (-9) 1024) (.split (.box (-83) (-23) 2048) (.box (-83) (-21) 2048) (.box (-81) (-23) 2048) (.box (-81) (-21) 2048)) (.box (-41) (-9) 1024))),by decide +kernel⟩

private theorem cover04p37 : Certified face04.2 face04.1 (-11) (-1) 256 :=
  ⟨(.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)),by decide +kernel⟩

private theorem cover04p39 : Certified face04.2 face04.1 (-19) (-7) 512 :=
  ⟨(.split (.box (-39) (-15) 1024) (.split (.box (-79) (-27) 2048) (.box (-79) (-25) 2048) (.box (-77) (-27) 2048) (.box (-77) (-25) 2048)) (.box (-37) (-15) 1024) (.split (.box (-75) (-27) 2048) (.box (-75) (-25) 2048) (.box (-73) (-27) 2048) (.box (-73) (-25) 2048))),by decide +kernel⟩

private theorem cover04p40 : Certified face04.2 face04.1 (-19) (-5) 512 :=
  ⟨(.split (.split (.box (-79) (-23) 2048) (.box (-79) (-21) 2048) (.box (-77) (-23) 2048) (.box (-77) (-21) 2048)) (.box (-39) (-9) 1024) (.split (.box (-75) (-23) 2048) (.box (-75) (-21) 2048) (.box (-73) (-23) 2048) (.box (-73) (-21) 2048)) (.box (-37) (-9) 1024)),by decide +kernel⟩

private theorem cover04p41 : Certified face04.2 face04.1 (-17) (-7) 512 :=
  ⟨(.split (.box (-35) (-15) 1024) (.split (.box (-71) (-27) 2048) (.box (-71) (-25) 2048) (.box (-69) (-27) 2048) (.box (-69) (-25) 2048)) (.box (-33) (-15) 1024) (.split (.box (-67) (-27) 2048) (.box (-67) (-25) 2048) (.box (-65) (-27) 2048) (.box (-65) (-25) 2048))),by decide +kernel⟩

private theorem cover04p42 : Certified face04.2 face04.1 (-17) (-5) 512 :=
  ⟨(.split (.split (.split (.box (-143) (-47) 4096) (.box (-143) (-45) 4096) (.box (-141) (-47) 4096) (.box (-141) (-45) 4096)) (.box (-71) (-21) 2048) (.split (.box (-139) (-47) 4096) (.box (-139) (-45) 4096) (.box (-137) (-47) 4096) (.box (-137) (-45) 4096)) (.box (-69) (-21) 2048)) (.split (.box (-71) (-19) 2048) (.box (-71) (-17) 2048) (.box (-69) (-19) 2048) (.box (-69) (-17) 2048)) (.split (.split (.box (-135) (-47) 4096) (.box (-135) (-45) 4096) (.box (-133) (-47) 4096) (.box (-133) (-45) 4096)) (.box (-67) (-21) 2048) (.box (-65) (-23) 2048) (.split (.box (-131) (-43) 4096) (.box (-131) (-41) 4096) (.box (-129) (-43) 4096) (.box (-129) (-41) 4096))) (.split (.box (-67) (-19) 2048) (.box (-67) (-17) 2048) (.box (-65) (-19) 2048) (.box (-65) (-17) 2048))),by decide +kernel⟩

private theorem cover04d38 : Certified face04.2 face04.1 (-9) (-3) 256 :=
  merge (-9) (-3) 256 cover04p39 cover04p40 cover04p41 cover04p42

private theorem cover04p43 : Certified face04.2 face04.1 (-9) (-1) 256 :=
  ⟨(.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover04d35 : Certified face04.2 face04.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover04p36 cover04p37 cover04d38 cover04p43

private theorem cover04d31 : Certified face04.2 face04.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover04p32 cover04p33 cover04p34 cover04d35

private theorem cover04p44 : Certified face04.2 face04.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover04p46 : Certified face04.2 face04.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover04p49 : Certified face04.2 face04.1 (-15) (-7) 512 :=
  ⟨(.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)),by decide +kernel⟩

private theorem cover04p51 : Certified face04.2 face04.1 (-31) (-11) 1024 :=
  ⟨(.split (.box (-63) (-23) 2048) (.split (.box (-127) (-43) 4096) (.box (-127) (-41) 4096) (.box (-125) (-43) 4096) (.box (-125) (-41) 4096)) (.box (-61) (-23) 2048) (.split (.box (-123) (-43) 4096) (.box (-123) (-41) 4096) (.box (-121) (-43) 4096) (.box (-121) (-41) 4096))),by decide +kernel⟩

private theorem cover04p52 : Certified face04.2 face04.1 (-31) (-9) 1024 :=
  ⟨(.split (.split (.box (-127) (-39) 4096) (.box (-127) (-37) 4096) (.box (-125) (-39) 4096) (.box (-125) (-37) 4096)) (.box (-63) (-17) 2048) (.split (.box (-123) (-39) 4096) (.box (-123) (-37) 4096) (.box (-121) (-39) 4096) (.box (-121) (-37) 4096)) (.box (-61) (-17) 2048)),by decide +kernel⟩

private theorem cover04p53 : Certified face04.2 face04.1 (-29) (-11) 1024 :=
  ⟨(.split (.box (-59) (-23) 2048) (.split (.box (-119) (-43) 4096) (.box (-119) (-41) 4096) (.box (-117) (-43) 4096) (.split (.box (-235) (-83) 8192) (.box (-235) (-81) 8192) (.box (-233) (-83) 8192) (.box (-233) (-81) 8192))) (.box (-57) (-23) 2048) (.split (.box (-115) (-43) 4096) (.split (.box (-231) (-83) 8192) (.box (-231) (-81) 8192) (.box (-229) (-83) 8192) (.box (-229) (-81) 8192)) (.box (-113) (-43) 4096) (.split (.box (-227) (-83) 8192) (.box (-227) (-81) 8192) (.box (-225) (-83) 8192) (.box (-225) (-81) 8192)))),by decide +kernel⟩

private theorem cover04p54 : Certified face04.2 face04.1 (-29) (-9) 1024 :=
  ⟨(.split (.split (.box (-119) (-39) 4096) (.box (-119) (-37) 4096) (.box (-117) (-39) 4096) (.box (-117) (-37) 4096)) (.box (-59) (-17) 2048) (.split (.box (-115) (-39) 4096) (.box (-115) (-37) 4096) (.box (-113) (-39) 4096) (.box (-113) (-37) 4096)) (.box (-57) (-17) 2048)),by decide +kernel⟩

private theorem cover04d50 : Certified face04.2 face04.1 (-15) (-5) 512 :=
  merge (-15) (-5) 512 cover04p51 cover04p52 cover04p53 cover04p54

private theorem cover04p55 : Certified face04.2 face04.1 (-13) (-7) 512 :=
  ⟨(.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)),by decide +kernel⟩

private theorem cover04p57 : Certified face04.2 face04.1 (-27) (-11) 1024 :=
  ⟨(.split (.box (-55) (-23) 2048) (.split (.box (-111) (-43) 4096) (.box (-111) (-41) 4096) (.box (-109) (-43) 4096) (.box (-109) (-41) 4096)) (.box (-53) (-23) 2048) (.split (.box (-107) (-43) 4096) (.box (-107) (-41) 4096) (.box (-105) (-43) 4096) (.box (-105) (-41) 4096))),by decide +kernel⟩

private theorem cover04p58 : Certified face04.2 face04.1 (-27) (-9) 1024 :=
  ⟨(.split (.split (.box (-111) (-39) 4096) (.box (-111) (-37) 4096) (.split (.box (-219) (-79) 8192) (.box (-219) (-77) 8192) (.box (-217) (-79) 8192) (.box (-217) (-77) 8192)) (.split (.box (-219) (-75) 8192) (.box (-219) (-73) 8192) (.box (-217) (-75) 8192) (.box (-217) (-73) 8192))) (.box (-55) (-17) 2048) (.split (.split (.box (-215) (-79) 8192) (.box (-215) (-77) 8192) (.box (-213) (-79) 8192) (.box (-213) (-77) 8192)) (.split (.box (-215) (-75) 8192) (.box (-215) (-73) 8192) (.box (-213) (-75) 8192) (.box (-213) (-73) 8192)) (.split (.box (-211) (-79) 8192) (.box (-211) (-77) 8192) (.box (-209) (-79) 8192) (.box (-209) (-77) 8192)) (.split (.box (-211) (-75) 8192) (.box (-211) (-73) 8192) (.box (-209) (-75) 8192) (.box (-209) (-73) 8192))) (.box (-53) (-17) 2048)),by decide +kernel⟩

private theorem cover04p59 : Certified face04.2 face04.1 (-25) (-11) 1024 :=
  ⟨(.split (.box (-51) (-23) 2048) (.split (.box (-103) (-43) 4096) (.box (-103) (-41) 4096) (.box (-101) (-43) 4096) (.box (-101) (-41) 4096)) (.box (-49) (-23) 2048) (.box (-49) (-21) 2048)),by decide +kernel⟩

private theorem cover04p61 : Certified face04.2 face04.1 (-51) (-19) 2048 :=
  ⟨(.split (.split (.box (-207) (-79) 8192) (.box (-207) (-77) 8192) (.box (-205) (-79) 8192) (.box (-205) (-77) 8192)) (.split (.box (-207) (-75) 8192) (.box (-207) (-73) 8192) (.box (-205) (-75) 8192) (.box (-205) (-73) 8192)) (.split (.box (-203) (-79) 8192) (.box (-203) (-77) 8192) (.box (-201) (-79) 8192) (.box (-201) (-77) 8192)) (.split (.box (-203) (-75) 8192) (.box (-203) (-73) 8192) (.box (-201) (-75) 8192) (.box (-201) (-73) 8192))),by decide +kernel⟩

private theorem cover04p62 : Certified face04.2 face04.1 (-51) (-17) 2048 :=
  ⟨(.split (.box (-103) (-35) 4096) (.box (-103) (-33) 4096) (.box (-101) (-35) 4096) (.box (-101) (-33) 4096)),by decide +kernel⟩

private theorem cover04p63 : Certified face04.2 face04.1 (-49) (-19) 2048 :=
  ⟨(.split (.split (.box (-199) (-79) 8192) (.box (-199) (-77) 8192) (.box (-197) (-79) 8192) (.box (-197) (-77) 8192)) (.split (.box (-199) (-75) 8192) (.box (-199) (-73) 8192) (.box (-197) (-75) 8192) (.box (-197) (-73) 8192)) (.split (.box (-195) (-79) 8192) (.box (-195) (-77) 8192) (.box (-193) (-79) 8192) (.box (-193) (-77) 8192)) (.split (.box (-195) (-75) 8192) (.box (-195) (-73) 8192) (.box (-193) (-75) 8192) (.box (-193) (-73) 8192))),by decide +kernel⟩

private theorem cover04p64 : Certified face04.2 face04.1 (-49) (-17) 2048 :=
  ⟨(.split (.box (-99) (-35) 4096) (.box (-99) (-33) 4096) (.split (.box (-195) (-71) 8192) (.box (-195) (-69) 8192) (.box (-193) (-71) 8192) (.box (-193) (-69) 8192)) (.box (-97) (-33) 4096)),by decide +kernel⟩

private theorem cover04d60 : Certified face04.2 face04.1 (-25) (-9) 1024 :=
  merge (-25) (-9) 1024 cover04p61 cover04p62 cover04p63 cover04p64

private theorem cover04d56 : Certified face04.2 face04.1 (-13) (-5) 512 :=
  merge (-13) (-5) 512 cover04p57 cover04p58 cover04p59 cover04d60

private theorem cover04d48 : Certified face04.2 face04.1 (-7) (-3) 256 :=
  merge (-7) (-3) 256 cover04p49 cover04d50 cover04p55 cover04d56

private theorem cover04p65 : Certified face04.2 face04.1 (-7) (-1) 256 :=
  ⟨(.split (.split (.box (-31) (-7) 1024) (.box (-31) (-5) 1024) (.box (-29) (-7) 1024) (.box (-29) (-5) 1024)) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.box (-25) (-7) 1024) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover04p67 : Certified face04.2 face04.1 (-11) (-7) 512 :=
  ⟨(.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)),by decide +kernel⟩

private theorem cover04p69 : Certified face04.2 face04.1 (-23) (-11) 1024 :=
  ⟨(.split (.box (-47) (-23) 2048) (.box (-47) (-21) 2048) (.box (-45) (-23) 2048) (.box (-45) (-21) 2048)),by decide +kernel⟩

private theorem cover04p71 : Certified face04.2 face04.1 (-47) (-19) 2048 :=
  ⟨(.split (.box (-95) (-39) 4096) (.split (.box (-191) (-75) 8192) (.box (-191) (-73) 8192) (.box (-189) (-75) 8192) (.box (-189) (-73) 8192)) (.box (-93) (-39) 4096) (.split (.box (-187) (-75) 8192) (.box (-187) (-73) 8192) (.box (-185) (-75) 8192) (.box (-185) (-73) 8192))),by decide +kernel⟩

private theorem cover04p72 : Certified face04.2 face04.1 (-47) (-17) 2048 :=
  ⟨(.split (.split (.box (-191) (-71) 8192) (.box (-191) (-69) 8192) (.box (-189) (-71) 8192) (.box (-189) (-69) 8192)) (.box (-95) (-33) 4096) (.split (.box (-187) (-71) 8192) (.box (-187) (-69) 8192) (.box (-185) (-71) 8192) (.box (-185) (-69) 8192)) (.box (-93) (-33) 4096)),by decide +kernel⟩

private theorem cover04p73 : Certified face04.2 face04.1 (-45) (-19) 2048 :=
  ⟨(.split (.box (-91) (-39) 4096) (.split (.box (-183) (-75) 8192) (.box (-183) (-73) 8192) (.box (-181) (-75) 8192) (.box (-181) (-73) 8192)) (.box (-89) (-39) 4096) (.split (.box (-179) (-75) 8192) (.box (-179) (-73) 8192) (.box (-177) (-75) 8192) (.box (-177) (-73) 8192))),by decide +kernel⟩

private theorem cover04p74 : Certified face04.2 face04.1 (-45) (-17) 2048 :=
  ⟨(.split (.split (.box (-183) (-71) 8192) (.box (-183) (-69) 8192) (.box (-181) (-71) 8192) (.box (-181) (-69) 8192)) (.box (-91) (-33) 4096) (.split (.box (-179) (-71) 8192) (.box (-179) (-69) 8192) (.box (-177) (-71) 8192) (.box (-177) (-69) 8192)) (.box (-89) (-33) 4096)),by decide +kernel⟩

private theorem cover04d70 : Certified face04.2 face04.1 (-23) (-9) 1024 :=
  merge (-23) (-9) 1024 cover04p71 cover04p72 cover04p73 cover04p74

private theorem cover04p75 : Certified face04.2 face04.1 (-21) (-11) 1024 :=
  ⟨(.split (.box (-43) (-23) 2048) (.box (-43) (-21) 2048) (.box (-41) (-23) 2048) (.box (-41) (-21) 2048)),by decide +kernel⟩

private theorem cover04p76 : Certified face04.2 face04.1 (-21) (-9) 1024 :=
  ⟨(.split (.split (.box (-87) (-39) 4096) (.box (-87) (-37) 4096) (.box (-85) (-39) 4096) (.box (-85) (-37) 4096)) (.split (.box (-87) (-35) 4096) (.box (-87) (-33) 4096) (.box (-85) (-35) 4096) (.box (-85) (-33) 4096)) (.split (.box (-83) (-39) 4096) (.box (-83) (-37) 4096) (.box (-81) (-39) 4096) (.box (-81) (-37) 4096)) (.split (.box (-83) (-35) 4096) (.box (-83) (-33) 4096) (.box (-81) (-35) 4096) (.box (-81) (-33) 4096))),by decide +kernel⟩

private theorem cover04d68 : Certified face04.2 face04.1 (-11) (-5) 512 :=
  merge (-11) (-5) 512 cover04p69 cover04d70 cover04p75 cover04p76

private theorem cover04p77 : Certified face04.2 face04.1 (-9) (-7) 512 :=
  ⟨(.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)),by decide +kernel⟩

private theorem cover04p78 : Certified face04.2 face04.1 (-9) (-5) 512 :=
  ⟨(.split (.split (.box (-39) (-23) 2048) (.box (-39) (-21) 2048) (.box (-37) (-23) 2048) (.box (-37) (-21) 2048)) (.split (.box (-39) (-19) 2048) (.split (.box (-79) (-35) 4096) (.box (-79) (-33) 4096) (.box (-77) (-35) 4096) (.box (-77) (-33) 4096)) (.box (-37) (-19) 2048) (.split (.box (-75) (-35) 4096) (.box (-75) (-33) 4096) (.box (-73) (-35) 4096) (.box (-73) (-33) 4096))) (.box (-17) (-11) 1024) (.split (.box (-35) (-19) 2048) (.box (-35) (-17) 2048) (.box (-33) (-19) 2048) (.box (-33) (-17) 2048))),by decide +kernel⟩

private theorem cover04d66 : Certified face04.2 face04.1 (-5) (-3) 256 :=
  merge (-5) (-3) 256 cover04p67 cover04d68 cover04p77 cover04p78

private theorem cover04p79 : Certified face04.2 face04.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.split (.box (-47) (-15) 2048) (.box (-47) (-13) 2048) (.box (-45) (-15) 2048) (.box (-45) (-13) 2048)) (.box (-23) (-5) 1024) (.split (.box (-43) (-15) 2048) (.box (-43) (-13) 2048) (.box (-41) (-15) 2048) (.box (-41) (-13) 2048)) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.split (.box (-39) (-15) 2048) (.box (-39) (-13) 2048) (.box (-37) (-15) 2048) (.box (-37) (-13) 2048)) (.box (-19) (-5) 1024) (.split (.box (-35) (-15) 2048) (.box (-35) (-13) 2048) (.box (-33) (-15) 2048) (.box (-33) (-13) 2048)) (.box (-17) (-5) 1024)) (.box (-9) (-1) 512)),by decide +kernel⟩

private theorem cover04d47 : Certified face04.2 face04.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover04d48 cover04p65 cover04d66 cover04p79

private theorem cover04p80 : Certified face04.2 face04.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover04p82 : Certified face04.2 face04.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.split (.box (-31) (-19) 2048) (.box (-31) (-17) 2048) (.box (-29) (-19) 2048) (.box (-29) (-17) 2048)) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover04p83 : Certified face04.2 face04.1 (-3) (-1) 256 :=
  ⟨(.split (.split (.split (.box (-31) (-15) 2048) (.box (-31) (-13) 2048) (.box (-29) (-15) 2048) (.box (-29) (-13) 2048)) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)) (.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem cover04p84 : Certified face04.2 face04.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover04p86 : Certified face04.2 face04.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover04p87 : Certified face04.2 face04.1 (-3) (-1) 512 :=
  ⟨(.split (.split (.box (-15) (-7) 2048) (.box (-15) (-5) 2048) (.box (-13) (-7) 2048) (.box (-13) (-5) 2048)) (.split (.box (-15) (-3) 2048) (.box (-15) (-1) 2048) (.box (-13) (-3) 2048) (.box (-13) (-1) 2048)) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.box (-9) (-5) 2048)) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.box (-9) (-3) 2048) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover04p88 : Certified face04.2 face04.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover04p89 : Certified face04.2 face04.1 (-1) (-1) 512 :=
  ⟨(.split (.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.box (-5) (-5) 2048)) (.split (.split (.box (-15) (-7) 4096) (.box (-15) (-5) 4096) (.box (-13) (-7) 4096) (.box (-13) (-5) 4096)) (.box (-7) (-1) 2048) (.split (.box (-11) (-7) 4096) (.box (-11) (-5) 4096) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)) (.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.box (-9) (-3) 4096) (.split (.box (-19) (-3) 8192) (.box (-19) (-1) 8192) (.box (-17) (-3) 8192) (.box (-17) (-1) 8192)))) (.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)) (.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048))),by decide +kernel⟩

private theorem cover04d85 : Certified face04.2 face04.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover04p86 cover04p87 cover04p88 cover04p89

private theorem cover04d81 : Certified face04.2 face04.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover04p82 cover04p83 cover04p84 cover04d85

private theorem cover04d45 : Certified face04.2 face04.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover04p46 cover04d47 cover04p80 cover04d81

private theorem cover04d29 : Certified face04.2 face04.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover04p30 cover04d31 cover04p44 cover04d45

private theorem cover04d17 : Certified face04.2 face04.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover04p18 cover04d19 cover04p28 cover04d29

private theorem cover04d9 : Certified face04.2 face04.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover04p10 cover04d11 cover04p16 cover04d17

private theorem cover04d5 : Certified face04.2 face04.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover04p6 cover04p7 cover04p8 cover04d9

private theorem cover04d1 : Certified face04.2 face04.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover04p2 cover04p3 cover04p4 cover04d5

private theorem cover04p91 : Certified face04.2 face04.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover04p92 : Certified face04.2 face04.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover04p94 : Certified face04.2 face04.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.box (-9) 1 32) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover04p95 : Certified face04.2 face04.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover04p97 : Certified face04.2 face04.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.split (.box (-27) 1 128) (.box (-27) 3 128) (.box (-25) 1 128) (.box (-25) 3 128)) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover04p98 : Certified face04.2 face04.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover04p100 : Certified face04.2 face04.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.box (-11) 1 128) (.box (-11) 3 128) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover04p101 : Certified face04.2 face04.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover04p103 : Certified face04.2 face04.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)) (.split (.box (-11) 1 256) (.box (-11) 3 256) (.box (-9) 1 256) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))) (.split (.box (-11) 5 256) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.box (-9) 7 256))),by decide +kernel⟩

private theorem cover04p104 : Certified face04.2 face04.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover04p106 : Certified face04.2 face04.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.split (.box (-15) 5 512) (.box (-15) 7 512) (.box (-13) 5 512) (.box (-13) 7 512)) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512))),by decide +kernel⟩

private theorem cover04p107 : Certified face04.2 face04.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.box (-7) 7 256) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover04p109 : Certified face04.2 face04.1 (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.split (.box (-15) 5 1024) (.box (-15) 7 1024) (.box (-13) 5 1024) (.box (-13) 7 1024)) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.split (.box (-19) 13 2048) (.box (-19) 15 2048) (.box (-17) 13 2048) (.box (-17) 15 2048)))),by decide +kernel⟩

private theorem cover04p110 : Certified face04.2 face04.1 (-3) 3 256 :=
  ⟨(.split (.split (.box (-15) 9 1024) (.box (-15) 11 1024) (.box (-13) 9 1024) (.box (-13) 11 1024)) (.split (.box (-15) 13 1024) (.box (-15) 15 1024) (.box (-13) 13 1024) (.box (-13) 15 1024)) (.split (.box (-11) 9 1024) (.box (-11) 11 1024) (.split (.box (-19) 17 2048) (.box (-19) 19 2048) (.box (-17) 17 2048) (.box (-17) 19 2048)) (.box (-9) 11 1024)) (.split (.box (-11) 13 1024) (.box (-11) 15 1024) (.box (-9) 13 1024) (.box (-9) 15 1024))),by decide +kernel⟩

private theorem cover04p112 : Certified face04.2 face04.1 (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem cover04p113 : Certified face04.2 face04.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover04p115 : Certified face04.2 face04.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem cover04p116 : Certified face04.2 face04.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover04p117 : Certified face04.2 face04.1 (-1) 1 1024 :=
  ⟨(.split (.split (.box (-7) 1 4096) (.box (-7) 3 4096) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.box (-5) 5 4096) (.box (-5) 7 4096)) (.split (.box (-3) 1 4096) (.box (-3) 3 4096) (.box (-1) 1 4096) (.box (-1) 3 4096)) (.split (.box (-3) 5 4096) (.box (-3) 7 4096) (.box (-1) 5 4096) (.box (-1) 7 4096))),by decide +kernel⟩

private theorem cover04p118 : Certified face04.2 face04.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.box (-3) 7 2048) (.split (.box (-3) 9 4096) (.box (-3) 11 4096) (.box (-1) 9 4096) (.box (-1) 11 4096)) (.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.box (-1) 13 4096) (.box (-1) 15 4096))),by decide +kernel⟩

private theorem cover04d114 : Certified face04.2 face04.1 (-1) 1 512 :=
  merge (-1) 1 512 cover04p115 cover04p116 cover04p117 cover04p118

private theorem cover04p119 : Certified face04.2 face04.1 (-1) 3 512 :=
  ⟨(.split (.box (-3) 5 1024) (.box (-3) 7 1024) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover04d111 : Certified face04.2 face04.1 (-1) 1 256 :=
  merge (-1) 1 256 cover04p112 cover04p113 cover04d114 cover04p119

private theorem cover04p120 : Certified face04.2 face04.1 (-1) 3 256 :=
  ⟨(.split (.split (.split (.box (-15) 17 2048) (.box (-15) 19 2048) (.box (-13) 17 2048) (.box (-13) 19 2048)) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)) (.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover04d108 : Certified face04.2 face04.1 (-1) 1 128 :=
  merge (-1) 1 128 cover04p109 cover04p110 cover04d111 cover04p120

private theorem cover04p122 : Certified face04.2 face04.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover04p123 : Certified face04.2 face04.1 (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem cover04p124 : Certified face04.2 face04.1 (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.split (.box (-3) 37 2048) (.box (-3) 39 2048) (.box (-1) 37 2048) (.box (-1) 39 2048))) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover04p125 : Certified face04.2 face04.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.split (.box (-3) 49 2048) (.box (-3) 51 2048) (.box (-1) 49 2048) (.box (-1) 51 2048)) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover04d121 : Certified face04.2 face04.1 (-1) 3 128 :=
  merge (-1) 3 128 cover04p122 cover04p123 cover04p124 cover04p125

private theorem cover04d105 : Certified face04.2 face04.1 (-1) 1 64 :=
  merge (-1) 1 64 cover04p106 cover04p107 cover04d108 cover04d121

private theorem cover04p126 : Certified face04.2 face04.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover04d102 : Certified face04.2 face04.1 (-1) 1 32 :=
  merge (-1) 1 32 cover04p103 cover04p104 cover04d105 cover04p126

private theorem cover04p127 : Certified face04.2 face04.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover04d99 : Certified face04.2 face04.1 (-1) 1 16 :=
  merge (-1) 1 16 cover04p100 cover04p101 cover04d102 cover04p127

private theorem cover04p128 : Certified face04.2 face04.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover04d96 : Certified face04.2 face04.1 (-1) 1 8 :=
  merge (-1) 1 8 cover04p97 cover04p98 cover04d99 cover04p128

private theorem cover04p129 : Certified face04.2 face04.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover04d93 : Certified face04.2 face04.1 (-1) 1 4 :=
  merge (-1) 1 4 cover04p94 cover04p95 cover04d96 cover04p129

private theorem cover04p130 : Certified face04.2 face04.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover04d90 : Certified face04.2 face04.1 (-1) 1 2 :=
  merge (-1) 1 2 cover04p91 cover04p92 cover04d93 cover04p130

private theorem cover04p132 : Certified face04.2 face04.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover04p134 : Certified face04.2 face04.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover04p136 : Certified face04.2 face04.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover04p138 : Certified face04.2 face04.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover04p139 : Certified face04.2 face04.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover04p140 : Certified face04.2 face04.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover04p141 : Certified face04.2 face04.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover04d137 : Certified face04.2 face04.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover04p138 cover04p139 cover04p140 cover04p141

private theorem cover04p142 : Certified face04.2 face04.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover04p143 : Certified face04.2 face04.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover04d135 : Certified face04.2 face04.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover04p136 cover04d137 cover04p142 cover04p143

private theorem cover04p144 : Certified face04.2 face04.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover04p145 : Certified face04.2 face04.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover04d133 : Certified face04.2 face04.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover04p134 cover04d135 cover04p144 cover04p145

private theorem cover04p146 : Certified face04.2 face04.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover04p147 : Certified face04.2 face04.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover04d131 : Certified face04.2 face04.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover04p132 cover04d133 cover04p146 cover04p147

private theorem cover04p156 : Certified face04.2 face04.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)) (.split (.box 1 13 4096) (.box 1 15 4096) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover04p157 : Certified face04.2 face04.1 1 3 512 :=
  ⟨(.split (.split (.split (.box 1 17 4096) (.box 1 19 4096) (.box 3 17 4096) (.box 3 19 4096)) (.split (.box 1 21 4096) (.box 1 23 4096) (.box 3 21 4096) (.box 3 23 4096)) (.box 3 9 2048) (.box 3 11 2048)) (.split (.split (.box 1 25 4096) (.box 1 27 4096) (.box 3 25 4096) (.box 3 27 4096)) (.box 1 15 2048) (.split (.box 5 25 4096) (.box 5 27 4096) (.box 7 25 4096) (.box 7 27 4096)) (.split (.box 5 29 4096) (.box 5 31 4096) (.box 7 29 4096) (.box 7 31 4096))) (.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)) (.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048))),by decide +kernel⟩

private theorem cover04p158 : Certified face04.2 face04.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover04p159 : Certified face04.2 face04.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover04d155 : Certified face04.2 face04.1 1 1 256 :=
  merge 1 1 256 cover04p156 cover04p157 cover04p158 cover04p159

private theorem cover04p161 : Certified face04.2 face04.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)) (.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover04p162 : Certified face04.2 face04.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover04p163 : Certified face04.2 face04.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover04p164 : Certified face04.2 face04.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover04d160 : Certified face04.2 face04.1 1 3 256 :=
  merge 1 3 256 cover04p161 cover04p162 cover04p163 cover04p164

private theorem cover04p165 : Certified face04.2 face04.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover04p166 : Certified face04.2 face04.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover04d154 : Certified face04.2 face04.1 1 1 128 :=
  merge 1 1 128 cover04d155 cover04d160 cover04p165 cover04p166

private theorem cover04p169 : Certified face04.2 face04.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover04p170 : Certified face04.2 face04.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.split (.box 1 93 4096) (.box 1 95 4096) (.box 3 93 4096) (.box 3 95 4096)) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover04p171 : Certified face04.2 face04.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover04p172 : Certified face04.2 face04.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.split (.box 9 45 2048) (.box 9 47 2048) (.box 11 45 2048) (.box 11 47 2048)) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover04d168 : Certified face04.2 face04.1 1 5 256 :=
  merge 1 5 256 cover04p169 cover04p170 cover04p171 cover04p172

private theorem cover04p174 : Certified face04.2 face04.1 1 13 512 :=
  ⟨(.split (.split (.split (.box 1 97 4096) (.box 1 99 4096) (.box 3 97 4096) (.box 3 99 4096)) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover04p175 : Certified face04.2 face04.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover04p176 : Certified face04.2 face04.1 3 13 512 :=
  ⟨(.split (.split (.box 9 49 2048) (.box 9 51 2048) (.box 11 49 2048) (.box 11 51 2048)) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover04p177 : Certified face04.2 face04.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover04d173 : Certified face04.2 face04.1 1 7 256 :=
  merge 1 7 256 cover04p174 cover04p175 cover04p176 cover04p177

private theorem cover04p178 : Certified face04.2 face04.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover04p179 : Certified face04.2 face04.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover04d167 : Certified face04.2 face04.1 1 3 128 :=
  merge 1 3 128 cover04d168 cover04d173 cover04p178 cover04p179

private theorem cover04p180 : Certified face04.2 face04.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover04p181 : Certified face04.2 face04.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover04d153 : Certified face04.2 face04.1 1 1 64 :=
  merge 1 1 64 cover04d154 cover04d167 cover04p180 cover04p181

private theorem cover04p182 : Certified face04.2 face04.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.split (.box 5 33 1024) (.box 5 35 1024) (.box 7 33 1024) (.box 7 35 1024)) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover04p183 : Certified face04.2 face04.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover04p184 : Certified face04.2 face04.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover04d152 : Certified face04.2 face04.1 1 1 32 :=
  merge 1 1 32 cover04d153 cover04p182 cover04p183 cover04p184

private theorem cover04p185 : Certified face04.2 face04.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover04p186 : Certified face04.2 face04.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover04p187 : Certified face04.2 face04.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover04d151 : Certified face04.2 face04.1 1 1 16 :=
  merge 1 1 16 cover04d152 cover04p185 cover04p186 cover04p187

private theorem cover04p188 : Certified face04.2 face04.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover04p189 : Certified face04.2 face04.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover04p190 : Certified face04.2 face04.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover04d150 : Certified face04.2 face04.1 1 1 8 :=
  merge 1 1 8 cover04d151 cover04p188 cover04p189 cover04p190

private theorem cover04p191 : Certified face04.2 face04.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover04p192 : Certified face04.2 face04.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover04p193 : Certified face04.2 face04.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover04d149 : Certified face04.2 face04.1 1 1 4 :=
  merge 1 1 4 cover04d150 cover04p191 cover04p192 cover04p193

private theorem cover04p194 : Certified face04.2 face04.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover04p195 : Certified face04.2 face04.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover04p196 : Certified face04.2 face04.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover04d148 : Certified face04.2 face04.1 1 1 2 :=
  merge 1 1 2 cover04d149 cover04p194 cover04p195 cover04p196

private theorem cover04d0 : Certified face04.2 face04.1 0 0 1 :=
  merge 0 0 1 cover04d1 cover04d90 cover04d131 cover04d148

theorem cover04 : Certified face04.2 face04.1 0 0 1 := cover04d0

end Page.Affine.Box
