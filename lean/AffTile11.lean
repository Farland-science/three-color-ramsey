module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover11p2 : Certified face11.2 face11.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover11p3 : Certified face11.2 face11.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover11p4 : Certified face11.2 face11.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover11p6 : Certified face11.2 face11.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover11p7 : Certified face11.2 face11.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover11p8 : Certified face11.2 face11.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.box (-7) (-9) 32) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover11p10 : Certified face11.2 face11.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover11p12 : Certified face11.2 face11.1 (-7) (-3) 32 :=
  ⟨(.split (.split (.box (-31) (-15) 128) (.box (-31) (-13) 128) (.box (-29) (-15) 128) (.box (-29) (-13) 128)) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.split (.box (-27) (-15) 128) (.box (-27) (-13) 128) (.box (-25) (-15) 128) (.box (-25) (-13) 128)) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover11p13 : Certified face11.2 face11.1 (-7) (-1) 32 :=
  ⟨(.split (.split (.box (-31) (-7) 128) (.box (-31) (-5) 128) (.box (-29) (-7) 128) (.box (-29) (-5) 128)) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover11p14 : Certified face11.2 face11.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover11p15 : Certified face11.2 face11.1 (-5) (-1) 32 :=
  ⟨(.split (.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)) (.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)) (.split (.split (.box (-39) (-15) 256) (.box (-39) (-13) 256) (.box (-37) (-15) 256) (.box (-37) (-13) 256)) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.split (.box (-35) (-15) 256) (.box (-35) (-13) 256) (.box (-33) (-15) 256) (.box (-33) (-13) 256)) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))) (.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128))),by decide +kernel⟩

private theorem cover11d11 : Certified face11.2 face11.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover11p12 cover11p13 cover11p14 cover11p15

private theorem cover11p16 : Certified face11.2 face11.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.box (-7) (-9) 64) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover11p18 : Certified face11.2 face11.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover11p20 : Certified face11.2 face11.1 (-7) (-3) 64 :=
  ⟨(.split (.split (.box (-31) (-15) 256) (.box (-31) (-13) 256) (.box (-29) (-15) 256) (.box (-29) (-13) 256)) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.split (.box (-51) (-19) 512) (.box (-51) (-17) 512) (.box (-49) (-19) 512) (.box (-49) (-17) 512)))),by decide +kernel⟩

private theorem cover11p21 : Certified face11.2 face11.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover11p22 : Certified face11.2 face11.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.split (.box (-47) (-19) 512) (.box (-47) (-17) 512) (.box (-45) (-19) 512) (.box (-45) (-17) 512)) (.box (-21) (-11) 256) (.split (.box (-43) (-19) 512) (.box (-43) (-17) 512) (.box (-41) (-19) 512) (.box (-41) (-17) 512))) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.split (.box (-39) (-19) 512) (.box (-39) (-17) 512) (.box (-37) (-19) 512) (.box (-37) (-17) 512)) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover11p24 : Certified face11.2 face11.1 (-11) (-3) 128 :=
  ⟨(.split (.split (.box (-47) (-15) 512) (.box (-47) (-13) 512) (.box (-45) (-15) 512) (.box (-45) (-13) 512)) (.box (-23) (-5) 256) (.split (.box (-43) (-15) 512) (.box (-43) (-13) 512) (.box (-41) (-15) 512) (.box (-41) (-13) 512)) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover11p25 : Certified face11.2 face11.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover11p26 : Certified face11.2 face11.1 (-9) (-3) 128 :=
  ⟨(.split (.split (.box (-39) (-15) 512) (.box (-39) (-13) 512) (.box (-37) (-15) 512) (.box (-37) (-13) 512)) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.split (.box (-35) (-15) 512) (.box (-35) (-13) 512) (.box (-33) (-15) 512) (.split (.box (-67) (-27) 1024) (.box (-67) (-25) 1024) (.box (-65) (-27) 1024) (.box (-65) (-25) 1024))) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem cover11p27 : Certified face11.2 face11.1 (-9) (-1) 128 :=
  ⟨(.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem cover11d23 : Certified face11.2 face11.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover11p24 cover11p25 cover11p26 cover11p27

private theorem cover11d19 : Certified face11.2 face11.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover11p20 cover11p21 cover11p22 cover11d23

private theorem cover11p28 : Certified face11.2 face11.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.box (-7) (-9) 128) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover11p30 : Certified face11.2 face11.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover11p33 : Certified face11.2 face11.1 (-15) (-7) 256 :=
  ⟨(.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)),by decide +kernel⟩

private theorem cover11p34 : Certified face11.2 face11.1 (-15) (-5) 256 :=
  ⟨(.split (.split (.box (-63) (-23) 1024) (.box (-63) (-21) 1024) (.box (-61) (-23) 1024) (.box (-61) (-21) 1024)) (.box (-31) (-9) 512) (.split (.box (-59) (-23) 1024) (.box (-59) (-21) 1024) (.box (-57) (-23) 1024) (.box (-57) (-21) 1024)) (.split (.box (-59) (-19) 1024) (.box (-59) (-17) 1024) (.box (-57) (-19) 1024) (.box (-57) (-17) 1024))),by decide +kernel⟩

private theorem cover11p35 : Certified face11.2 face11.1 (-13) (-7) 256 :=
  ⟨(.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)),by decide +kernel⟩

private theorem cover11p36 : Certified face11.2 face11.1 (-13) (-5) 256 :=
  ⟨(.split (.split (.box (-55) (-23) 1024) (.box (-55) (-21) 1024) (.box (-53) (-23) 1024) (.box (-53) (-21) 1024)) (.split (.box (-55) (-19) 1024) (.box (-55) (-17) 1024) (.box (-53) (-19) 1024) (.box (-53) (-17) 1024)) (.split (.box (-51) (-23) 1024) (.box (-51) (-21) 1024) (.box (-49) (-23) 1024) (.box (-49) (-21) 1024)) (.split (.box (-51) (-19) 1024) (.box (-51) (-17) 1024) (.box (-49) (-19) 1024) (.box (-49) (-17) 1024))),by decide +kernel⟩

private theorem cover11d32 : Certified face11.2 face11.1 (-7) (-3) 128 :=
  merge (-7) (-3) 128 cover11p33 cover11p34 cover11p35 cover11p36

private theorem cover11p37 : Certified face11.2 face11.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.box (-15) (-1) 256) (.split (.box (-27) (-7) 512) (.box (-27) (-5) 512) (.split (.box (-51) (-15) 1024) (.box (-51) (-13) 1024) (.box (-49) (-15) 1024) (.box (-49) (-13) 1024)) (.box (-25) (-5) 512)) (.split (.box (-27) (-3) 512) (.box (-27) (-1) 512) (.box (-25) (-3) 512) (.box (-25) (-1) 512))),by decide +kernel⟩

private theorem cover11p38 : Certified face11.2 face11.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.split (.box (-47) (-23) 1024) (.box (-47) (-21) 1024) (.box (-45) (-23) 1024) (.box (-45) (-21) 1024)) (.split (.box (-47) (-19) 1024) (.box (-47) (-17) 1024) (.box (-45) (-19) 1024) (.box (-45) (-17) 1024)) (.box (-21) (-11) 512) (.split (.box (-43) (-19) 1024) (.box (-43) (-17) 1024) (.box (-41) (-19) 1024) (.box (-41) (-17) 1024))) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.split (.box (-39) (-19) 1024) (.box (-39) (-17) 1024) (.box (-37) (-19) 1024) (.box (-37) (-17) 1024)) (.box (-17) (-11) 512) (.split (.box (-35) (-19) 1024) (.box (-35) (-17) 1024) (.box (-33) (-19) 1024) (.box (-33) (-17) 1024)))),by decide +kernel⟩

private theorem cover11p39 : Certified face11.2 face11.1 (-5) (-1) 128 :=
  ⟨(.split (.split (.split (.box (-47) (-15) 1024) (.box (-47) (-13) 1024) (.box (-45) (-15) 1024) (.box (-45) (-13) 1024)) (.box (-23) (-5) 512) (.split (.box (-43) (-15) 1024) (.box (-43) (-13) 1024) (.box (-41) (-15) 1024) (.box (-41) (-13) 1024)) (.box (-21) (-5) 512)) (.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)) (.split (.split (.box (-39) (-15) 1024) (.box (-39) (-13) 1024) (.box (-37) (-15) 1024) (.box (-37) (-13) 1024)) (.box (-19) (-5) 512) (.split (.box (-35) (-15) 1024) (.box (-35) (-13) 1024) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)) (.split (.box (-35) (-11) 1024) (.box (-35) (-9) 1024) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))) (.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512))),by decide +kernel⟩

private theorem cover11d31 : Certified face11.2 face11.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover11d32 cover11p37 cover11p38 cover11p39

private theorem cover11p40 : Certified face11.2 face11.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover11p42 : Certified face11.2 face11.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.split (.box (-31) (-19) 1024) (.box (-31) (-17) 1024) (.box (-29) (-19) 1024) (.box (-29) (-17) 1024)) (.box (-13) (-11) 512) (.split (.box (-27) (-19) 1024) (.box (-27) (-17) 1024) (.box (-25) (-19) 1024) (.box (-25) (-17) 1024))) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover11p44 : Certified face11.2 face11.1 (-7) (-3) 256 :=
  ⟨(.split (.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.split (.box (-55) (-27) 2048) (.box (-55) (-25) 2048) (.box (-53) (-27) 2048) (.box (-53) (-25) 2048)) (.box (-25) (-15) 1024) (.split (.box (-51) (-27) 2048) (.box (-51) (-25) 2048) (.box (-49) (-27) 2048) (.box (-49) (-25) 2048))) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.box (-25) (-11) 1024) (.box (-25) (-9) 1024))),by decide +kernel⟩

private theorem cover11p45 : Certified face11.2 face11.1 (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.box (-13) (-3) 512) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover11p47 : Certified face11.2 face11.1 (-11) (-7) 512 :=
  ⟨(.split (.box (-23) (-15) 1024) (.split (.box (-47) (-27) 2048) (.box (-47) (-25) 2048) (.box (-45) (-27) 2048) (.box (-45) (-25) 2048)) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)),by decide +kernel⟩

private theorem cover11p48 : Certified face11.2 face11.1 (-11) (-5) 512 :=
  ⟨(.split (.box (-23) (-11) 1024) (.box (-23) (-9) 1024) (.split (.box (-43) (-23) 2048) (.box (-43) (-21) 2048) (.box (-41) (-23) 2048) (.box (-41) (-21) 2048)) (.split (.box (-43) (-19) 2048) (.box (-43) (-17) 2048) (.box (-41) (-19) 2048) (.box (-41) (-17) 2048))),by decide +kernel⟩

private theorem cover11p49 : Certified face11.2 face11.1 (-9) (-7) 512 :=
  ⟨(.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)),by decide +kernel⟩

private theorem cover11p50 : Certified face11.2 face11.1 (-9) (-5) 512 :=
  ⟨(.split (.split (.box (-39) (-23) 2048) (.box (-39) (-21) 2048) (.box (-37) (-23) 2048) (.box (-37) (-21) 2048)) (.split (.box (-39) (-19) 2048) (.box (-39) (-17) 2048) (.box (-37) (-19) 2048) (.box (-37) (-17) 2048)) (.split (.box (-35) (-23) 2048) (.box (-35) (-21) 2048) (.box (-33) (-23) 2048) (.box (-33) (-21) 2048)) (.split (.box (-35) (-19) 2048) (.box (-35) (-17) 2048) (.box (-33) (-19) 2048) (.box (-33) (-17) 2048))),by decide +kernel⟩

private theorem cover11d46 : Certified face11.2 face11.1 (-5) (-3) 256 :=
  merge (-5) (-3) 256 cover11p47 cover11p48 cover11p49 cover11p50

private theorem cover11p51 : Certified face11.2 face11.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.split (.box (-35) (-15) 2048) (.box (-35) (-13) 2048) (.box (-33) (-15) 2048) (.box (-33) (-13) 2048)) (.box (-17) (-5) 1024)) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem cover11d43 : Certified face11.2 face11.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover11p44 cover11p45 cover11d46 cover11p51

private theorem cover11p52 : Certified face11.2 face11.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover11p54 : Certified face11.2 face11.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.split (.box (-31) (-23) 2048) (.box (-31) (-21) 2048) (.box (-29) (-23) 2048) (.box (-29) (-21) 2048)) (.split (.box (-31) (-19) 2048) (.box (-31) (-17) 2048) (.box (-29) (-19) 2048) (.box (-29) (-17) 2048)) (.box (-13) (-11) 1024) (.split (.box (-27) (-19) 2048) (.box (-27) (-17) 2048) (.box (-25) (-19) 2048) (.box (-25) (-17) 2048))) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.split (.box (-23) (-19) 2048) (.box (-23) (-17) 2048) (.box (-21) (-19) 2048) (.box (-21) (-17) 2048)) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover11p56 : Certified face11.2 face11.1 (-7) (-3) 512 :=
  ⟨(.split (.split (.box (-31) (-15) 2048) (.box (-31) (-13) 2048) (.box (-29) (-15) 2048) (.box (-29) (-13) 2048)) (.box (-15) (-5) 1024) (.split (.box (-27) (-15) 2048) (.box (-27) (-13) 2048) (.box (-25) (-15) 2048) (.box (-25) (-13) 2048)) (.split (.box (-27) (-11) 2048) (.box (-27) (-9) 2048) (.box (-25) (-11) 2048) (.box (-25) (-9) 2048))),by decide +kernel⟩

private theorem cover11p57 : Certified face11.2 face11.1 (-7) (-1) 512 :=
  ⟨(.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)),by decide +kernel⟩

private theorem cover11p58 : Certified face11.2 face11.1 (-5) (-3) 512 :=
  ⟨(.split (.split (.box (-23) (-15) 2048) (.box (-23) (-13) 2048) (.box (-21) (-15) 2048) (.box (-21) (-13) 2048)) (.split (.box (-23) (-11) 2048) (.box (-23) (-9) 2048) (.box (-21) (-11) 2048) (.box (-21) (-9) 2048)) (.split (.box (-19) (-15) 2048) (.box (-19) (-13) 2048) (.box (-17) (-15) 2048) (.box (-17) (-13) 2048)) (.split (.box (-19) (-11) 2048) (.box (-19) (-9) 2048) (.box (-17) (-11) 2048) (.box (-17) (-9) 2048))),by decide +kernel⟩

private theorem cover11p59 : Certified face11.2 face11.1 (-5) (-1) 512 :=
  ⟨(.split (.split (.box (-23) (-7) 2048) (.box (-23) (-5) 2048) (.box (-21) (-7) 2048) (.box (-21) (-5) 2048)) (.box (-11) (-1) 1024) (.split (.box (-19) (-7) 2048) (.box (-19) (-5) 2048) (.box (-17) (-7) 2048) (.box (-17) (-5) 2048)) (.split (.box (-19) (-3) 2048) (.box (-19) (-1) 2048) (.box (-17) (-3) 2048) (.box (-17) (-1) 2048))),by decide +kernel⟩

private theorem cover11d55 : Certified face11.2 face11.1 (-3) (-1) 256 :=
  merge (-3) (-1) 256 cover11p56 cover11p57 cover11p58 cover11p59

private theorem cover11p60 : Certified face11.2 face11.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover11p62 : Certified face11.2 face11.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.split (.box (-15) (-11) 2048) (.split (.box (-31) (-19) 4096) (.box (-31) (-17) 4096) (.box (-29) (-19) 4096) (.box (-29) (-17) 4096)) (.box (-13) (-11) 2048) (.box (-13) (-9) 2048)) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover11p64 : Certified face11.2 face11.1 (-7) (-3) 1024 :=
  ⟨(.split (.split (.box (-31) (-15) 4096) (.box (-31) (-13) 4096) (.box (-29) (-15) 4096) (.box (-29) (-13) 4096)) (.split (.box (-31) (-11) 4096) (.box (-31) (-9) 4096) (.box (-29) (-11) 4096) (.box (-29) (-9) 4096)) (.split (.box (-27) (-15) 4096) (.box (-27) (-13) 4096) (.box (-25) (-15) 4096) (.box (-25) (-13) 4096)) (.split (.box (-27) (-11) 4096) (.box (-27) (-9) 4096) (.box (-25) (-11) 4096) (.box (-25) (-9) 4096))),by decide +kernel⟩

private theorem cover11p65 : Certified face11.2 face11.1 (-7) (-1) 1024 :=
  ⟨(.split (.box (-15) (-3) 2048) (.box (-15) (-1) 2048) (.split (.box (-27) (-7) 4096) (.box (-27) (-5) 4096) (.box (-25) (-7) 4096) (.box (-25) (-5) 4096)) (.box (-13) (-1) 2048)),by decide +kernel⟩

private theorem cover11p66 : Certified face11.2 face11.1 (-5) (-3) 1024 :=
  ⟨(.split (.split (.box (-23) (-15) 4096) (.box (-23) (-13) 4096) (.box (-21) (-15) 4096) (.box (-21) (-13) 4096)) (.split (.box (-23) (-11) 4096) (.box (-23) (-9) 4096) (.split (.box (-43) (-23) 8192) (.box (-43) (-21) 8192) (.box (-41) (-23) 8192) (.box (-41) (-21) 8192)) (.split (.box (-43) (-19) 8192) (.box (-43) (-17) 8192) (.box (-41) (-19) 8192) (.box (-41) (-17) 8192))) (.box (-9) (-7) 2048) (.split (.split (.box (-39) (-23) 8192) (.box (-39) (-21) 8192) (.box (-37) (-23) 8192) (.box (-37) (-21) 8192)) (.split (.box (-39) (-19) 8192) (.box (-39) (-17) 8192) (.box (-37) (-19) 8192) (.split (.box (-75) (-35) 16384) (.box (-75) (-33) 16384) (.box (-73) (-35) 16384) (.box (-73) (-33) 16384))) (.box (-17) (-11) 4096) (.split (.box (-35) (-19) 8192) (.box (-35) (-17) 8192) (.box (-33) (-19) 8192) (.box (-33) (-17) 8192)))),by decide +kernel⟩

private theorem cover11p68 : Certified face11.2 face11.1 (-11) (-3) 2048 :=
  ⟨(.split (.box (-23) (-7) 4096) (.box (-23) (-5) 4096) (.split (.box (-43) (-15) 8192) (.box (-43) (-13) 8192) (.box (-41) (-15) 8192) (.box (-41) (-13) 8192)) (.box (-21) (-5) 4096)),by decide +kernel⟩

private theorem cover11p69 : Certified face11.2 face11.1 (-11) (-1) 2048 :=
  ⟨(.split (.box (-23) (-3) 4096) (.box (-23) (-1) 4096) (.box (-21) (-3) 4096) (.box (-21) (-1) 4096)),by decide +kernel⟩

private theorem cover11p70 : Certified face11.2 face11.1 (-9) (-3) 2048 :=
  ⟨(.split (.split (.box (-39) (-15) 8192) (.box (-39) (-13) 8192) (.split (.box (-75) (-31) 16384) (.box (-75) (-29) 16384) (.box (-73) (-31) 16384) (.box (-73) (-29) 16384)) (.box (-37) (-13) 8192)) (.split (.box (-39) (-11) 8192) (.box (-39) (-9) 8192) (.box (-37) (-11) 8192) (.box (-37) (-9) 8192)) (.split (.split (.box (-71) (-31) 16384) (.box (-71) (-29) 16384) (.box (-69) (-31) 16384) (.box (-69) (-29) 16384)) (.box (-35) (-13) 8192) (.box (-33) (-15) 8192) (.box (-33) (-13) 8192)) (.split (.box (-35) (-11) 8192) (.box (-35) (-9) 8192) (.box (-33) (-11) 8192) (.box (-33) (-9) 8192))),by decide +kernel⟩

private theorem cover11p71 : Certified face11.2 face11.1 (-9) (-1) 2048 :=
  ⟨(.split (.box (-19) (-3) 4096) (.box (-19) (-1) 4096) (.box (-17) (-3) 4096) (.box (-17) (-1) 4096)),by decide +kernel⟩

private theorem cover11d67 : Certified face11.2 face11.1 (-5) (-1) 1024 :=
  merge (-5) (-1) 1024 cover11p68 cover11p69 cover11p70 cover11p71

private theorem cover11d63 : Certified face11.2 face11.1 (-3) (-1) 512 :=
  merge (-3) (-1) 512 cover11p64 cover11p65 cover11p66 cover11d67

private theorem cover11p72 : Certified face11.2 face11.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover11p74 : Certified face11.2 face11.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover11p75 : Certified face11.2 face11.1 (-3) (-1) 1024 :=
  ⟨(.split (.split (.box (-15) (-7) 4096) (.split (.box (-31) (-11) 8192) (.box (-31) (-9) 8192) (.box (-29) (-11) 8192) (.box (-29) (-9) 8192)) (.box (-13) (-7) 4096) (.box (-13) (-5) 4096)) (.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)) (.split (.box (-11) (-7) 4096) (.box (-11) (-5) 4096) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)) (.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.box (-9) (-3) 4096) (.box (-9) (-1) 4096))),by decide +kernel⟩

private theorem cover11p76 : Certified face11.2 face11.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover11p77 : Certified face11.2 face11.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover11d73 : Certified face11.2 face11.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover11p74 cover11p75 cover11p76 cover11p77

private theorem cover11d61 : Certified face11.2 face11.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover11p62 cover11d63 cover11p72 cover11d73

private theorem cover11d53 : Certified face11.2 face11.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover11p54 cover11d55 cover11p60 cover11d61

private theorem cover11d41 : Certified face11.2 face11.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover11p42 cover11d43 cover11p52 cover11d53

private theorem cover11d29 : Certified face11.2 face11.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover11p30 cover11d31 cover11p40 cover11d41

private theorem cover11d17 : Certified face11.2 face11.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover11p18 cover11d19 cover11p28 cover11d29

private theorem cover11d9 : Certified face11.2 face11.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover11p10 cover11d11 cover11p16 cover11d17

private theorem cover11d5 : Certified face11.2 face11.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover11p6 cover11p7 cover11p8 cover11d9

private theorem cover11d1 : Certified face11.2 face11.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover11p2 cover11p3 cover11p4 cover11d5

private theorem cover11p79 : Certified face11.2 face11.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover11p80 : Certified face11.2 face11.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover11p82 : Certified face11.2 face11.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.split (.box (-19) 1 64) (.box (-19) 3 64) (.box (-17) 1 64) (.box (-17) 3 64)) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover11p83 : Certified face11.2 face11.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover11p85 : Certified face11.2 face11.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover11p86 : Certified face11.2 face11.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover11p88 : Certified face11.2 face11.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover11p89 : Certified face11.2 face11.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover11p91 : Certified face11.2 face11.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)) (.split (.box (-11) 1 256) (.box (-11) 3 256) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.box (-17) 3 512)) (.box (-9) 3 256)) (.split (.box (-11) 5 256) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.split (.box (-19) 13 512) (.box (-19) 15 512) (.box (-17) 13 512) (.box (-17) 15 512)))),by decide +kernel⟩

private theorem cover11p92 : Certified face11.2 face11.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover11p94 : Certified face11.2 face11.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.split (.box (-15) 5 512) (.box (-15) 7 512) (.box (-13) 5 512) (.box (-13) 7 512)) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512))),by decide +kernel⟩

private theorem cover11p95 : Certified face11.2 face11.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover11p97 : Certified face11.2 face11.1 (-3) 1 256 :=
  ⟨(.split (.split (.box (-15) 1 1024) (.box (-15) 3 1024) (.box (-13) 1 1024) (.box (-13) 3 1024)) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover11p98 : Certified face11.2 face11.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem cover11p100 : Certified face11.2 face11.1 (-3) 1 512 :=
  ⟨(.split (.split (.box (-15) 1 2048) (.box (-15) 3 2048) (.box (-13) 1 2048) (.box (-13) 3 2048)) (.box (-7) 3 1024) (.split (.box (-11) 1 2048) (.box (-11) 3 2048) (.split (.box (-19) 1 4096) (.box (-19) 3 4096) (.box (-17) 1 4096) (.box (-17) 3 4096)) (.box (-9) 3 2048)) (.split (.box (-11) 5 2048) (.box (-11) 7 2048) (.box (-9) 5 2048) (.box (-9) 7 2048))),by decide +kernel⟩

private theorem cover11p101 : Certified face11.2 face11.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.split (.box (-11) 9 2048) (.box (-11) 11 2048) (.box (-9) 9 2048) (.box (-9) 11 2048)) (.split (.box (-11) 13 2048) (.box (-11) 15 2048) (.box (-9) 13 2048) (.box (-9) 15 2048))),by decide +kernel⟩

private theorem cover11p103 : Certified face11.2 face11.1 (-3) 1 1024 :=
  ⟨(.split (.split (.box (-15) 1 4096) (.box (-15) 3 4096) (.box (-13) 1 4096) (.box (-13) 3 4096)) (.split (.box (-15) 5 4096) (.box (-15) 7 4096) (.box (-13) 5 4096) (.box (-13) 7 4096)) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.split (.box (-11) 5 4096) (.box (-11) 7 4096) (.box (-9) 5 4096) (.box (-9) 7 4096))),by decide +kernel⟩

private theorem cover11p104 : Certified face11.2 face11.1 (-3) 3 1024 :=
  ⟨(.split (.split (.box (-15) 9 4096) (.box (-15) 11 4096) (.box (-13) 9 4096) (.box (-13) 11 4096)) (.split (.box (-15) 13 4096) (.box (-15) 15 4096) (.box (-13) 13 4096) (.box (-13) 15 4096)) (.split (.box (-11) 9 4096) (.box (-11) 11 4096) (.box (-9) 9 4096) (.box (-9) 11 4096)) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover11p105 : Certified face11.2 face11.1 (-1) 1 1024 :=
  ⟨(.split (.split (.box (-7) 1 4096) (.box (-7) 3 4096) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.box (-5) 5 4096) (.box (-5) 7 4096)) (.box (-1) 1 2048) (.box (-1) 3 2048)),by decide +kernel⟩

private theorem cover11p106 : Certified face11.2 face11.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.split (.box (-7) 13 4096) (.box (-7) 15 4096) (.box (-5) 13 4096) (.box (-5) 15 4096)) (.box (-1) 5 2048) (.box (-1) 7 2048)),by decide +kernel⟩

private theorem cover11d102 : Certified face11.2 face11.1 (-1) 1 512 :=
  merge (-1) 1 512 cover11p103 cover11p104 cover11p105 cover11p106

private theorem cover11p107 : Certified face11.2 face11.1 (-1) 3 512 :=
  ⟨(.split (.split (.box (-7) 9 2048) (.box (-7) 11 2048) (.box (-5) 9 2048) (.box (-5) 11 2048)) (.split (.box (-7) 13 2048) (.box (-7) 15 2048) (.box (-5) 13 2048) (.box (-5) 15 2048)) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.box (-1) 9 2048) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover11d99 : Certified face11.2 face11.1 (-1) 1 256 :=
  merge (-1) 1 256 cover11p100 cover11p101 cover11d102 cover11p107

private theorem cover11p108 : Certified face11.2 face11.1 (-1) 3 256 :=
  ⟨(.split (.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)) (.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.split (.box (-3) 21 2048) (.box (-3) 23 2048) (.box (-1) 21 2048) (.box (-1) 23 2048))) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.split (.box (-3) 25 2048) (.box (-3) 27 2048) (.box (-1) 25 2048) (.box (-1) 27 2048)) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover11d96 : Certified face11.2 face11.1 (-1) 1 128 :=
  merge (-1) 1 128 cover11p97 cover11p98 cover11d99 cover11p108

private theorem cover11p109 : Certified face11.2 face11.1 (-1) 3 128 :=
  ⟨(.split (.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)) (.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)) (.split (.split (.box (-7) 17 1024) (.box (-7) 19 1024) (.box (-5) 17 1024) (.box (-5) 19 1024)) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.box (-1) 21 1024) (.box (-1) 23 1024))) (.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024)))),by decide +kernel⟩

private theorem cover11d93 : Certified face11.2 face11.1 (-1) 1 64 :=
  merge (-1) 1 64 cover11p94 cover11p95 cover11d96 cover11p109

private theorem cover11p110 : Certified face11.2 face11.1 (-1) 3 64 :=
  ⟨(.split (.split (.box (-7) 9 256) (.box (-7) 11 256) (.box (-5) 9 256) (.box (-5) 11 256)) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover11d90 : Certified face11.2 face11.1 (-1) 1 32 :=
  merge (-1) 1 32 cover11p91 cover11p92 cover11d93 cover11p110

private theorem cover11p111 : Certified face11.2 face11.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover11d87 : Certified face11.2 face11.1 (-1) 1 16 :=
  merge (-1) 1 16 cover11p88 cover11p89 cover11d90 cover11p111

private theorem cover11p112 : Certified face11.2 face11.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover11d84 : Certified face11.2 face11.1 (-1) 1 8 :=
  merge (-1) 1 8 cover11p85 cover11p86 cover11d87 cover11p112

private theorem cover11p113 : Certified face11.2 face11.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover11d81 : Certified face11.2 face11.1 (-1) 1 4 :=
  merge (-1) 1 4 cover11p82 cover11p83 cover11d84 cover11p113

private theorem cover11p114 : Certified face11.2 face11.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover11d78 : Certified face11.2 face11.1 (-1) 1 2 :=
  merge (-1) 1 2 cover11p79 cover11p80 cover11d81 cover11p114

private theorem cover11p116 : Certified face11.2 face11.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover11p118 : Certified face11.2 face11.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover11p120 : Certified face11.2 face11.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover11p122 : Certified face11.2 face11.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover11p123 : Certified face11.2 face11.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover11p124 : Certified face11.2 face11.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover11p125 : Certified face11.2 face11.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover11d121 : Certified face11.2 face11.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover11p122 cover11p123 cover11p124 cover11p125

private theorem cover11p126 : Certified face11.2 face11.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover11p127 : Certified face11.2 face11.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover11d119 : Certified face11.2 face11.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover11p120 cover11d121 cover11p126 cover11p127

private theorem cover11p128 : Certified face11.2 face11.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover11p129 : Certified face11.2 face11.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover11d117 : Certified face11.2 face11.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover11p118 cover11d119 cover11p128 cover11p129

private theorem cover11p130 : Certified face11.2 face11.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover11p131 : Certified face11.2 face11.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover11d115 : Certified face11.2 face11.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover11p116 cover11d117 cover11p130 cover11p131

private theorem cover11p140 : Certified face11.2 face11.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.box 1 5 2048) (.box 1 7 2048) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover11p141 : Certified face11.2 face11.1 1 3 512 :=
  ⟨(.split (.split (.box 1 9 2048) (.box 1 11 2048) (.box 3 9 2048) (.box 3 11 2048)) (.split (.box 1 13 2048) (.box 1 15 2048) (.box 3 13 2048) (.box 3 15 2048)) (.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)) (.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048))),by decide +kernel⟩

private theorem cover11p142 : Certified face11.2 face11.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover11p143 : Certified face11.2 face11.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover11d139 : Certified face11.2 face11.1 1 1 256 :=
  merge 1 1 256 cover11p140 cover11p141 cover11p142 cover11p143

private theorem cover11p145 : Certified face11.2 face11.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)) (.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover11p146 : Certified face11.2 face11.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover11p147 : Certified face11.2 face11.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover11p148 : Certified face11.2 face11.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover11d144 : Certified face11.2 face11.1 1 3 256 :=
  merge 1 3 256 cover11p145 cover11p146 cover11p147 cover11p148

private theorem cover11p149 : Certified face11.2 face11.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.box 5 3 512) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover11p150 : Certified face11.2 face11.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover11d138 : Certified face11.2 face11.1 1 1 128 :=
  merge 1 1 128 cover11d139 cover11d144 cover11p149 cover11p150

private theorem cover11p153 : Certified face11.2 face11.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover11p154 : Certified face11.2 face11.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover11p155 : Certified face11.2 face11.1 3 9 512 :=
  ⟨(.split (.box 5 17 1024) (.box 5 19 1024) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover11p156 : Certified face11.2 face11.1 3 11 512 :=
  ⟨(.split (.box 5 21 1024) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover11d152 : Certified face11.2 face11.1 1 5 256 :=
  merge 1 5 256 cover11p153 cover11p154 cover11p155 cover11p156

private theorem cover11p157 : Certified face11.2 face11.1 1 7 256 :=
  ⟨(.split (.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))) (.split (.box 1 29 1024) (.box 1 31 1024) (.box 3 29 1024) (.box 3 31 1024)) (.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)) (.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024))),by decide +kernel⟩

private theorem cover11p158 : Certified face11.2 face11.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover11p159 : Certified face11.2 face11.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover11d151 : Certified face11.2 face11.1 1 3 128 :=
  merge 1 3 128 cover11d152 cover11p157 cover11p158 cover11p159

private theorem cover11p160 : Certified face11.2 face11.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover11p161 : Certified face11.2 face11.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover11d137 : Certified face11.2 face11.1 1 1 64 :=
  merge 1 1 64 cover11d138 cover11d151 cover11p160 cover11p161

private theorem cover11p162 : Certified face11.2 face11.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover11p163 : Certified face11.2 face11.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover11p164 : Certified face11.2 face11.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover11d136 : Certified face11.2 face11.1 1 1 32 :=
  merge 1 1 32 cover11d137 cover11p162 cover11p163 cover11p164

private theorem cover11p165 : Certified face11.2 face11.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover11p166 : Certified face11.2 face11.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover11p167 : Certified face11.2 face11.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover11d135 : Certified face11.2 face11.1 1 1 16 :=
  merge 1 1 16 cover11d136 cover11p165 cover11p166 cover11p167

private theorem cover11p168 : Certified face11.2 face11.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover11p169 : Certified face11.2 face11.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover11p170 : Certified face11.2 face11.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover11d134 : Certified face11.2 face11.1 1 1 8 :=
  merge 1 1 8 cover11d135 cover11p168 cover11p169 cover11p170

private theorem cover11p171 : Certified face11.2 face11.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover11p172 : Certified face11.2 face11.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover11p173 : Certified face11.2 face11.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover11d133 : Certified face11.2 face11.1 1 1 4 :=
  merge 1 1 4 cover11d134 cover11p171 cover11p172 cover11p173

private theorem cover11p174 : Certified face11.2 face11.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover11p175 : Certified face11.2 face11.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover11p176 : Certified face11.2 face11.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover11d132 : Certified face11.2 face11.1 1 1 2 :=
  merge 1 1 2 cover11d133 cover11p174 cover11p175 cover11p176

private theorem cover11d0 : Certified face11.2 face11.1 0 0 1 :=
  merge 0 0 1 cover11d1 cover11d78 cover11d115 cover11d132

theorem cover11 : Certified face11.2 face11.1 0 0 1 := cover11d0

end Page.Affine.Box
