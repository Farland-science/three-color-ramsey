module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover17p2 : Certified face17.2 face17.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover17p3 : Certified face17.2 face17.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover17p4 : Certified face17.2 face17.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover17p6 : Certified face17.2 face17.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover17p7 : Certified face17.2 face17.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover17p8 : Certified face17.2 face17.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover17p10 : Certified face17.2 face17.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover17p12 : Certified face17.2 face17.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.box (-15) (-5) 64) (.box (-13) (-7) 64) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover17p13 : Certified face17.2 face17.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover17p14 : Certified face17.2 face17.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover17p16 : Certified face17.2 face17.1 (-11) (-3) 64 :=
  ⟨(.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.split (.box (-43) (-11) 256) (.box (-43) (-9) 256) (.box (-41) (-11) 256) (.box (-41) (-9) 256))),by decide +kernel⟩

private theorem cover17p17 : Certified face17.2 face17.1 (-11) (-1) 64 :=
  ⟨(.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.split (.box (-43) (-7) 256) (.box (-43) (-5) 256) (.box (-41) (-7) 256) (.box (-41) (-5) 256)) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem cover17p18 : Certified face17.2 face17.1 (-9) (-3) 64 :=
  ⟨(.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))),by decide +kernel⟩

private theorem cover17p19 : Certified face17.2 face17.1 (-9) (-1) 64 :=
  ⟨(.split (.split (.box (-39) (-7) 256) (.box (-39) (-5) 256) (.box (-37) (-7) 256) (.box (-37) (-5) 256)) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128)),by decide +kernel⟩

private theorem cover17d15 : Certified face17.2 face17.1 (-5) (-1) 32 :=
  merge (-5) (-1) 32 cover17p16 cover17p17 cover17p18 cover17p19

private theorem cover17d11 : Certified face17.2 face17.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover17p12 cover17p13 cover17p14 cover17d15

private theorem cover17p20 : Certified face17.2 face17.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover17p22 : Certified face17.2 face17.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover17p24 : Certified face17.2 face17.1 (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.box (-13) (-7) 128) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover17p25 : Certified face17.2 face17.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.split (.box (-31) (-3) 256) (.box (-31) (-1) 256) (.box (-29) (-3) 256) (.box (-29) (-1) 256)) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover17p26 : Certified face17.2 face17.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover17p28 : Certified face17.2 face17.1 (-11) (-3) 128 :=
  ⟨(.split (.box (-23) (-7) 256) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.box (-21) (-7) 256) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover17p29 : Certified face17.2 face17.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.split (.box (-43) (-7) 512) (.box (-43) (-5) 512) (.box (-41) (-7) 512) (.box (-41) (-5) 512)) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover17p30 : Certified face17.2 face17.1 (-9) (-3) 128 :=
  ⟨(.split (.box (-19) (-7) 256) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.box (-17) (-7) 256) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem cover17p31 : Certified face17.2 face17.1 (-9) (-1) 128 :=
  ⟨(.split (.split (.box (-39) (-7) 512) (.box (-39) (-5) 512) (.box (-37) (-7) 512) (.box (-37) (-5) 512)) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.split (.box (-35) (-3) 512) (.box (-35) (-1) 512) (.box (-33) (-3) 512) (.box (-33) (-1) 512))),by decide +kernel⟩

private theorem cover17d27 : Certified face17.2 face17.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover17p28 cover17p29 cover17p30 cover17p31

private theorem cover17d23 : Certified face17.2 face17.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover17p24 cover17p25 cover17p26 cover17d27

private theorem cover17p32 : Certified face17.2 face17.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover17p34 : Certified face17.2 face17.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover17p36 : Certified face17.2 face17.1 (-7) (-3) 128 :=
  ⟨(.split (.box (-15) (-7) 256) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)) (.split (.box (-27) (-11) 512) (.box (-27) (-9) 512) (.box (-25) (-11) 512) (.box (-25) (-9) 512))),by decide +kernel⟩

private theorem cover17p37 : Certified face17.2 face17.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.split (.box (-31) (-3) 512) (.box (-31) (-1) 512) (.box (-29) (-3) 512) (.box (-29) (-1) 512)) (.split (.box (-27) (-7) 512) (.split (.box (-55) (-11) 1024) (.box (-55) (-9) 1024) (.box (-53) (-11) 1024) (.box (-53) (-9) 1024)) (.box (-25) (-7) 512) (.split (.box (-51) (-11) 1024) (.box (-51) (-9) 1024) (.box (-49) (-11) 1024) (.box (-49) (-9) 1024))) (.split (.box (-27) (-3) 512) (.box (-27) (-1) 512) (.box (-25) (-3) 512) (.box (-25) (-1) 512))),by decide +kernel⟩

private theorem cover17p38 : Certified face17.2 face17.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.box (-23) (-9) 512) (.box (-21) (-11) 512) (.box (-21) (-9) 512)) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover17p40 : Certified face17.2 face17.1 (-11) (-3) 256 :=
  ⟨(.split (.box (-23) (-7) 512) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.box (-21) (-7) 512) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.box (-41) (-11) 1024) (.box (-41) (-9) 1024))),by decide +kernel⟩

private theorem cover17p41 : Certified face17.2 face17.1 (-11) (-1) 256 :=
  ⟨(.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)),by decide +kernel⟩

private theorem cover17p42 : Certified face17.2 face17.1 (-9) (-3) 256 :=
  ⟨(.split (.box (-19) (-7) 512) (.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.box (-37) (-11) 1024) (.box (-37) (-9) 1024)) (.box (-17) (-7) 512) (.split (.box (-35) (-11) 1024) (.box (-35) (-9) 1024) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))),by decide +kernel⟩

private theorem cover17p43 : Certified face17.2 face17.1 (-9) (-1) 256 :=
  ⟨(.split (.split (.box (-39) (-7) 1024) (.box (-39) (-5) 1024) (.box (-37) (-7) 1024) (.box (-37) (-5) 1024)) (.box (-19) (-1) 512) (.split (.box (-35) (-7) 1024) (.box (-35) (-5) 1024) (.box (-33) (-7) 1024) (.box (-33) (-5) 1024)) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover17d39 : Certified face17.2 face17.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover17p40 cover17p41 cover17p42 cover17p43

private theorem cover17d35 : Certified face17.2 face17.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover17p36 cover17p37 cover17p38 cover17d39

private theorem cover17p44 : Certified face17.2 face17.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover17p46 : Certified face17.2 face17.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover17p48 : Certified face17.2 face17.1 (-7) (-3) 256 :=
  ⟨(.split (.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.box (-25) (-11) 1024) (.box (-25) (-9) 1024))),by decide +kernel⟩

private theorem cover17p49 : Certified face17.2 face17.1 (-7) (-1) 256 :=
  ⟨(.split (.split (.box (-31) (-7) 1024) (.box (-31) (-5) 1024) (.box (-29) (-7) 1024) (.box (-29) (-5) 1024)) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.box (-25) (-7) 1024) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover17p50 : Certified face17.2 face17.1 (-5) (-3) 256 :=
  ⟨(.split (.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)) (.split (.box (-23) (-11) 1024) (.box (-23) (-9) 1024) (.box (-21) (-11) 1024) (.box (-21) (-9) 1024)) (.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)) (.split (.box (-19) (-11) 1024) (.box (-19) (-9) 1024) (.box (-17) (-11) 1024) (.box (-17) (-9) 1024))),by decide +kernel⟩

private theorem cover17p51 : Certified face17.2 face17.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.box (-17) (-7) 1024) (.box (-17) (-5) 1024)) (.box (-9) (-1) 512)),by decide +kernel⟩

private theorem cover17d47 : Certified face17.2 face17.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover17p48 cover17p49 cover17p50 cover17p51

private theorem cover17p52 : Certified face17.2 face17.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover17p54 : Certified face17.2 face17.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.box (-15) (-9) 1024) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover17p55 : Certified face17.2 face17.1 (-3) (-1) 256 :=
  ⟨(.split (.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)) (.box (-7) (-1) 512) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem cover17p56 : Certified face17.2 face17.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover17p58 : Certified face17.2 face17.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.box (-5) (-5) 1024)),by decide +kernel⟩

private theorem cover17p59 : Certified face17.2 face17.1 (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.box (-19) (-9) 4096) (.box (-17) (-11) 4096) (.box (-17) (-9) 4096))) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.box (-9) (-3) 2048) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover17p60 : Certified face17.2 face17.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.box (-3) (-5) 1024) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover17p62 : Certified face17.2 face17.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.split (.box (-31) (-19) 8192) (.box (-31) (-17) 8192) (.box (-29) (-19) 8192) (.box (-29) (-17) 8192)) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover17p64 : Certified face17.2 face17.1 (-7) (-3) 2048 :=
  ⟨(.split (.box (-15) (-7) 4096) (.box (-15) (-5) 4096) (.split (.box (-27) (-15) 8192) (.box (-27) (-13) 8192) (.box (-25) (-15) 8192) (.split (.box (-51) (-27) 16384) (.box (-51) (-25) 16384) (.box (-49) (-27) 16384) (.box (-49) (-25) 16384))) (.split (.box (-27) (-11) 8192) (.box (-27) (-9) 8192) (.box (-25) (-11) 8192) (.box (-25) (-9) 8192))),by decide +kernel⟩

private theorem cover17p65 : Certified face17.2 face17.1 (-7) (-1) 2048 :=
  ⟨(.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)),by decide +kernel⟩

private theorem cover17p66 : Certified face17.2 face17.1 (-5) (-3) 2048 :=
  ⟨(.split (.split (.box (-23) (-15) 8192) (.box (-23) (-13) 8192) (.box (-21) (-15) 8192) (.box (-21) (-13) 8192)) (.split (.split (.box (-47) (-23) 16384) (.box (-47) (-21) 16384) (.box (-45) (-23) 16384) (.box (-45) (-21) 16384)) (.box (-23) (-9) 8192) (.box (-21) (-11) 8192) (.box (-21) (-9) 8192)) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)),by decide +kernel⟩

private theorem cover17p67 : Certified face17.2 face17.1 (-5) (-1) 2048 :=
  ⟨(.split (.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.split (.box (-43) (-15) 16384) (.box (-43) (-13) 16384) (.box (-41) (-15) 16384) (.box (-41) (-13) 16384)) (.box (-21) (-5) 8192)) (.box (-11) (-1) 4096) (.split (.box (-19) (-7) 8192) (.box (-19) (-5) 8192) (.box (-17) (-7) 8192) (.box (-17) (-5) 8192)) (.split (.box (-19) (-3) 8192) (.box (-19) (-1) 8192) (.box (-17) (-3) 8192) (.box (-17) (-1) 8192))),by decide +kernel⟩

private theorem cover17d63 : Certified face17.2 face17.1 (-3) (-1) 1024 :=
  merge (-3) (-1) 1024 cover17p64 cover17p65 cover17p66 cover17p67

private theorem cover17p68 : Certified face17.2 face17.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover17p69 : Certified face17.2 face17.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.split (.box (-15) (-3) 8192) (.box (-15) (-1) 8192) (.box (-13) (-3) 8192) (.box (-13) (-1) 8192)) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover17d61 : Certified face17.2 face17.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover17p62 cover17d63 cover17p68 cover17p69

private theorem cover17d57 : Certified face17.2 face17.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover17p58 cover17p59 cover17p60 cover17d61

private theorem cover17d53 : Certified face17.2 face17.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover17p54 cover17p55 cover17p56 cover17d57

private theorem cover17d45 : Certified face17.2 face17.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover17p46 cover17d47 cover17p52 cover17d53

private theorem cover17d33 : Certified face17.2 face17.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover17p34 cover17d35 cover17p44 cover17d45

private theorem cover17d21 : Certified face17.2 face17.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover17p22 cover17d23 cover17p32 cover17d33

private theorem cover17d9 : Certified face17.2 face17.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover17p10 cover17d11 cover17p20 cover17d21

private theorem cover17d5 : Certified face17.2 face17.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover17p6 cover17p7 cover17p8 cover17d9

private theorem cover17d1 : Certified face17.2 face17.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover17p2 cover17p3 cover17p4 cover17d5

private theorem cover17p71 : Certified face17.2 face17.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover17p72 : Certified face17.2 face17.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover17p74 : Certified face17.2 face17.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.box (-5) 1 16) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover17p75 : Certified face17.2 face17.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover17p77 : Certified face17.2 face17.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover17p78 : Certified face17.2 face17.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover17p80 : Certified face17.2 face17.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover17p81 : Certified face17.2 face17.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover17p84 : Certified face17.2 face17.1 (-7) 1 128 :=
  ⟨(.split (.box (-15) 1 256) (.box (-15) 3 256) (.split (.box (-27) 1 512) (.box (-27) 3 512) (.box (-25) 1 512) (.box (-25) 3 512)) (.box (-13) 3 256)),by decide +kernel⟩

private theorem cover17p85 : Certified face17.2 face17.1 (-7) 3 128 :=
  ⟨(.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)),by decide +kernel⟩

private theorem cover17p86 : Certified face17.2 face17.1 (-5) 1 128 :=
  ⟨(.split (.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)) (.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.box (-17) 3 512)) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))),by decide +kernel⟩

private theorem cover17p87 : Certified face17.2 face17.1 (-5) 3 128 :=
  ⟨(.split (.box (-11) 5 256) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.box (-9) 7 256)),by decide +kernel⟩

private theorem cover17d83 : Certified face17.2 face17.1 (-3) 1 64 :=
  merge (-3) 1 64 cover17p84 cover17p85 cover17p86 cover17p87

private theorem cover17p88 : Certified face17.2 face17.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover17p90 : Certified face17.2 face17.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.split (.box (-27) 5 1024) (.box (-27) 7 1024) (.box (-25) 5 1024) (.box (-25) 7 1024))) (.split (.box (-15) 5 512) (.box (-15) 7 512) (.split (.box (-27) 9 1024) (.box (-27) 11 1024) (.box (-25) 9 1024) (.box (-25) 11 1024)) (.box (-13) 7 512)) (.split (.box (-11) 1 512) (.split (.box (-23) 5 1024) (.box (-23) 7 1024) (.box (-21) 5 1024) (.box (-21) 7 1024)) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.split (.box (-23) 9 1024) (.box (-23) 11 1024) (.box (-21) 9 1024) (.box (-21) 11 1024)) (.box (-11) 7 512) (.split (.box (-19) 9 1024) (.box (-19) 11 1024) (.box (-17) 9 1024) (.box (-17) 11 1024)) (.box (-9) 7 512))),by decide +kernel⟩

private theorem cover17p91 : Certified face17.2 face17.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.box (-7) 7 256) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.box (-5) 7 256)),by decide +kernel⟩

private theorem cover17p93 : Certified face17.2 face17.1 (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.box (-5) 3 512)),by decide +kernel⟩

private theorem cover17p94 : Certified face17.2 face17.1 (-3) 3 256 :=
  ⟨(.split (.split (.box (-15) 9 1024) (.box (-15) 11 1024) (.box (-13) 9 1024) (.box (-13) 11 1024)) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem cover17p96 : Certified face17.2 face17.1 (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem cover17p97 : Certified face17.2 face17.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover17p99 : Certified face17.2 face17.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.split (.box (-19) 1 8192) (.box (-19) 3 8192) (.box (-17) 1 8192) (.box (-17) 3 8192)) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem cover17p100 : Certified face17.2 face17.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover17p102 : Certified face17.2 face17.1 (-3) 1 2048 :=
  ⟨(.split (.split (.box (-15) 1 8192) (.box (-15) 3 8192) (.box (-13) 1 8192) (.box (-13) 3 8192)) (.split (.box (-15) 5 8192) (.box (-15) 7 8192) (.split (.box (-27) 9 16384) (.box (-27) 11 16384) (.box (-25) 9 16384) (.box (-25) 11 16384)) (.split (.box (-27) 13 16384) (.box (-27) 15 16384) (.box (-25) 13 16384) (.box (-25) 15 16384))) (.box (-5) 1 4096) (.split (.box (-11) 5 8192) (.box (-11) 7 8192) (.box (-9) 5 8192) (.box (-9) 7 8192))),by decide +kernel⟩

private theorem cover17p103 : Certified face17.2 face17.1 (-3) 3 2048 :=
  ⟨(.split (.split (.box (-15) 9 8192) (.box (-15) 11 8192) (.box (-13) 9 8192) (.box (-13) 11 8192)) (.box (-7) 7 4096) (.split (.split (.box (-23) 17 16384) (.box (-23) 19 16384) (.box (-21) 17 16384) (.box (-21) 19 16384)) (.box (-11) 11 8192) (.box (-9) 9 8192) (.box (-9) 11 8192)) (.split (.box (-11) 13 8192) (.box (-11) 15 8192) (.split (.box (-19) 25 16384) (.box (-19) 27 16384) (.box (-17) 25 16384) (.box (-17) 27 16384)) (.box (-9) 15 8192))),by decide +kernel⟩

private theorem cover17p104 : Certified face17.2 face17.1 (-1) 1 2048 :=
  ⟨(.split (.box (-3) 1 4096) (.box (-3) 3 4096) (.box (-1) 1 4096) (.box (-1) 3 4096)),by decide +kernel⟩

private theorem cover17p105 : Certified face17.2 face17.1 (-1) 3 2048 :=
  ⟨(.split (.box (-3) 5 4096) (.split (.box (-7) 13 8192) (.box (-7) 15 8192) (.box (-5) 13 8192) (.box (-5) 15 8192)) (.box (-1) 5 4096) (.box (-1) 7 4096)),by decide +kernel⟩

private theorem cover17d101 : Certified face17.2 face17.1 (-1) 1 1024 :=
  merge (-1) 1 1024 cover17p102 cover17p103 cover17p104 cover17p105

private theorem cover17p107 : Certified face17.2 face17.1 (-3) 5 2048 :=
  ⟨(.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.split (.box (-11) 17 8192) (.box (-11) 19 8192) (.box (-9) 17 8192) (.box (-9) 19 8192)) (.box (-5) 11 4096)),by decide +kernel⟩

private theorem cover17p108 : Certified face17.2 face17.1 (-3) 7 2048 :=
  ⟨(.box (-3) 7 2048),by decide +kernel⟩

private theorem cover17p109 : Certified face17.2 face17.1 (-1) 5 2048 :=
  ⟨(.split (.split (.box (-7) 17 8192) (.box (-7) 19 8192) (.box (-5) 17 8192) (.box (-5) 19 8192)) (.split (.box (-7) 21 8192) (.box (-7) 23 8192) (.box (-5) 21 8192) (.box (-5) 23 8192)) (.box (-1) 9 4096) (.split (.box (-3) 21 8192) (.box (-3) 23 8192) (.box (-1) 21 8192) (.box (-1) 23 8192))),by decide +kernel⟩

private theorem cover17p110 : Certified face17.2 face17.1 (-1) 7 2048 :=
  ⟨(.split (.split (.box (-7) 25 8192) (.box (-7) 27 8192) (.box (-5) 25 8192) (.box (-5) 27 8192)) (.box (-3) 15 4096) (.split (.box (-3) 25 8192) (.box (-3) 27 8192) (.box (-1) 25 8192) (.box (-1) 27 8192)) (.split (.box (-3) 29 8192) (.box (-3) 31 8192) (.box (-1) 29 8192) (.box (-1) 31 8192))),by decide +kernel⟩

private theorem cover17d106 : Certified face17.2 face17.1 (-1) 3 1024 :=
  merge (-1) 3 1024 cover17p107 cover17p108 cover17p109 cover17p110

private theorem cover17d98 : Certified face17.2 face17.1 (-1) 1 512 :=
  merge (-1) 1 512 cover17p99 cover17p100 cover17d101 cover17d106

private theorem cover17p111 : Certified face17.2 face17.1 (-1) 3 512 :=
  ⟨(.split (.box (-3) 5 1024) (.box (-3) 7 1024) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.split (.box (-3) 33 8192) (.box (-3) 35 8192) (.box (-1) 33 8192) (.box (-1) 35 8192)) (.split (.box (-3) 37 8192) (.box (-3) 39 8192) (.box (-1) 37 8192) (.box (-1) 39 8192))) (.split (.box (-3) 21 4096) (.box (-3) 23 4096) (.box (-1) 21 4096) (.box (-1) 23 4096))) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover17d95 : Certified face17.2 face17.1 (-1) 1 256 :=
  merge (-1) 1 256 cover17p96 cover17p97 cover17d98 cover17p111

private theorem cover17p112 : Certified face17.2 face17.1 (-1) 3 256 :=
  ⟨(.split (.box (-3) 5 512) (.box (-3) 7 512) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.box (-1) 9 1024) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover17d92 : Certified face17.2 face17.1 (-1) 1 128 :=
  merge (-1) 1 128 cover17p93 cover17p94 cover17d95 cover17p112

private theorem cover17p113 : Certified face17.2 face17.1 (-1) 3 128 :=
  ⟨(.split (.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)) (.box (-3) 7 256) (.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))) (.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024)))),by decide +kernel⟩

private theorem cover17d89 : Certified face17.2 face17.1 (-1) 1 64 :=
  merge (-1) 1 64 cover17p90 cover17p91 cover17d92 cover17p113

private theorem cover17p114 : Certified face17.2 face17.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover17d82 : Certified face17.2 face17.1 (-1) 1 32 :=
  merge (-1) 1 32 cover17d83 cover17p88 cover17d89 cover17p114

private theorem cover17p115 : Certified face17.2 face17.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover17d79 : Certified face17.2 face17.1 (-1) 1 16 :=
  merge (-1) 1 16 cover17p80 cover17p81 cover17d82 cover17p115

private theorem cover17p116 : Certified face17.2 face17.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover17d76 : Certified face17.2 face17.1 (-1) 1 8 :=
  merge (-1) 1 8 cover17p77 cover17p78 cover17d79 cover17p116

private theorem cover17p117 : Certified face17.2 face17.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover17d73 : Certified face17.2 face17.1 (-1) 1 4 :=
  merge (-1) 1 4 cover17p74 cover17p75 cover17d76 cover17p117

private theorem cover17p118 : Certified face17.2 face17.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover17d70 : Certified face17.2 face17.1 (-1) 1 2 :=
  merge (-1) 1 2 cover17p71 cover17p72 cover17d73 cover17p118

private theorem cover17p120 : Certified face17.2 face17.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover17p122 : Certified face17.2 face17.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover17p124 : Certified face17.2 face17.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover17p126 : Certified face17.2 face17.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover17p127 : Certified face17.2 face17.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover17p128 : Certified face17.2 face17.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover17p129 : Certified face17.2 face17.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover17d125 : Certified face17.2 face17.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover17p126 cover17p127 cover17p128 cover17p129

private theorem cover17p130 : Certified face17.2 face17.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover17p131 : Certified face17.2 face17.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover17d123 : Certified face17.2 face17.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover17p124 cover17d125 cover17p130 cover17p131

private theorem cover17p132 : Certified face17.2 face17.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover17p133 : Certified face17.2 face17.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover17d121 : Certified face17.2 face17.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover17p122 cover17d123 cover17p132 cover17p133

private theorem cover17p134 : Certified face17.2 face17.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover17p135 : Certified face17.2 face17.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover17d119 : Certified face17.2 face17.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover17p120 cover17d121 cover17p134 cover17p135

private theorem cover17p144 : Certified face17.2 face17.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)) (.split (.box 1 13 4096) (.split (.box 1 29 8192) (.box 1 31 8192) (.box 3 29 8192) (.box 3 31 8192)) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover17p147 : Certified face17.2 face17.1 1 9 2048 :=
  ⟨(.split (.split (.box 1 33 8192) (.box 1 35 8192) (.box 3 33 8192) (.box 3 35 8192)) (.split (.box 1 37 8192) (.box 1 39 8192) (.box 3 37 8192) (.box 3 39 8192)) (.box 3 17 4096) (.box 3 19 4096)),by decide +kernel⟩

private theorem cover17p148 : Certified face17.2 face17.1 1 11 2048 :=
  ⟨(.split (.split (.box 1 41 8192) (.box 1 43 8192) (.box 3 41 8192) (.box 3 43 8192)) (.split (.box 1 45 8192) (.box 1 47 8192) (.box 3 45 8192) (.box 3 47 8192)) (.split (.box 5 41 8192) (.box 5 43 8192) (.box 7 41 8192) (.box 7 43 8192)) (.split (.box 5 45 8192) (.box 5 47 8192) (.box 7 45 8192) (.box 7 47 8192))),by decide +kernel⟩

private theorem cover17p149 : Certified face17.2 face17.1 3 9 2048 :=
  ⟨(.split (.box 5 17 4096) (.box 5 19 4096) (.box 7 17 4096) (.box 7 19 4096)),by decide +kernel⟩

private theorem cover17p150 : Certified face17.2 face17.1 3 11 2048 :=
  ⟨(.split (.box 5 21 4096) (.box 5 23 4096) (.box 7 21 4096) (.box 7 23 4096)),by decide +kernel⟩

private theorem cover17d146 : Certified face17.2 face17.1 1 5 1024 :=
  merge 1 5 1024 cover17p147 cover17p148 cover17p149 cover17p150

private theorem cover17p152 : Certified face17.2 face17.1 1 13 2048 :=
  ⟨(.split (.split (.box 1 49 8192) (.box 1 51 8192) (.box 3 49 8192) (.box 3 51 8192)) (.box 1 27 4096) (.split (.box 5 49 8192) (.box 5 51 8192) (.box 7 49 8192) (.box 7 51 8192)) (.split (.box 5 53 8192) (.box 5 55 8192) (.box 7 53 8192) (.box 7 55 8192))),by decide +kernel⟩

private theorem cover17p153 : Certified face17.2 face17.1 1 15 2048 :=
  ⟨(.split (.box 1 29 4096) (.box 1 31 4096) (.split (.box 5 57 8192) (.box 5 59 8192) (.box 7 57 8192) (.box 7 59 8192)) (.box 3 31 4096)),by decide +kernel⟩

private theorem cover17p154 : Certified face17.2 face17.1 3 13 2048 :=
  ⟨(.split (.box 5 25 4096) (.box 5 27 4096) (.box 7 25 4096) (.box 7 27 4096)),by decide +kernel⟩

private theorem cover17p155 : Certified face17.2 face17.1 3 15 2048 :=
  ⟨(.split (.split (.box 9 57 8192) (.box 9 59 8192) (.box 11 57 8192) (.box 11 59 8192)) (.split (.box 9 61 8192) (.box 9 63 8192) (.box 11 61 8192) (.box 11 63 8192)) (.box 7 29 4096) (.box 7 31 4096)),by decide +kernel⟩

private theorem cover17d151 : Certified face17.2 face17.1 1 7 1024 :=
  merge 1 7 1024 cover17p152 cover17p153 cover17p154 cover17p155

private theorem cover17p156 : Certified face17.2 face17.1 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem cover17p157 : Certified face17.2 face17.1 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem cover17d145 : Certified face17.2 face17.1 1 3 512 :=
  merge 1 3 512 cover17d146 cover17d151 cover17p156 cover17p157

private theorem cover17p158 : Certified face17.2 face17.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover17p159 : Certified face17.2 face17.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover17d143 : Certified face17.2 face17.1 1 1 256 :=
  merge 1 1 256 cover17p144 cover17d145 cover17p158 cover17p159

private theorem cover17p162 : Certified face17.2 face17.1 1 9 1024 :=
  ⟨(.split (.split (.box 1 33 4096) (.box 1 35 4096) (.box 3 33 4096) (.box 3 35 4096)) (.split (.box 1 37 4096) (.box 1 39 4096) (.box 3 37 4096) (.box 3 39 4096)) (.split (.split (.box 9 65 8192) (.box 9 67 8192) (.box 11 65 8192) (.box 11 67 8192)) (.box 5 35 4096) (.box 7 33 4096) (.box 7 35 4096)) (.split (.box 5 37 4096) (.box 5 39 4096) (.box 7 37 4096) (.box 7 39 4096))),by decide +kernel⟩

private theorem cover17p163 : Certified face17.2 face17.1 1 11 1024 :=
  ⟨(.split (.box 1 21 2048) (.box 1 23 2048) (.split (.box 5 41 4096) (.box 5 43 4096) (.box 7 41 4096) (.box 7 43 4096)) (.split (.box 5 45 4096) (.box 5 47 4096) (.box 7 45 4096) (.box 7 47 4096))),by decide +kernel⟩

private theorem cover17p164 : Certified face17.2 face17.1 3 9 1024 :=
  ⟨(.split (.split (.box 9 33 4096) (.box 9 35 4096) (.box 11 33 4096) (.box 11 35 4096)) (.split (.box 9 37 4096) (.box 9 39 4096) (.box 11 37 4096) (.box 11 39 4096)) (.box 7 17 2048) (.box 7 19 2048)),by decide +kernel⟩

private theorem cover17p165 : Certified face17.2 face17.1 3 11 1024 :=
  ⟨(.split (.split (.box 9 41 4096) (.box 9 43 4096) (.box 11 41 4096) (.box 11 43 4096)) (.split (.box 9 45 4096) (.box 9 47 4096) (.box 11 45 4096) (.box 11 47 4096)) (.box 7 21 2048) (.box 7 23 2048)),by decide +kernel⟩

private theorem cover17d161 : Certified face17.2 face17.1 1 5 512 :=
  merge 1 5 512 cover17p162 cover17p163 cover17p164 cover17p165

private theorem cover17p166 : Certified face17.2 face17.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.split (.box 5 49 4096) (.box 5 51 4096) (.box 7 49 4096) (.box 7 51 4096)) (.split (.box 5 53 4096) (.box 5 55 4096) (.box 7 53 4096) (.box 7 55 4096))) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover17p167 : Certified face17.2 face17.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover17p168 : Certified face17.2 face17.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover17d160 : Certified face17.2 face17.1 1 3 256 :=
  merge 1 3 256 cover17d161 cover17p166 cover17p167 cover17p168

private theorem cover17p169 : Certified face17.2 face17.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover17p170 : Certified face17.2 face17.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover17d142 : Certified face17.2 face17.1 1 1 128 :=
  merge 1 1 128 cover17d143 cover17d160 cover17p169 cover17p170

private theorem cover17p173 : Certified face17.2 face17.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover17p174 : Certified face17.2 face17.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover17p175 : Certified face17.2 face17.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover17p176 : Certified face17.2 face17.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.split (.box 9 45 2048) (.box 9 47 2048) (.box 11 45 2048) (.box 11 47 2048)) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover17d172 : Certified face17.2 face17.1 1 5 256 :=
  merge 1 5 256 cover17p173 cover17p174 cover17p175 cover17p176

private theorem cover17p178 : Certified face17.2 face17.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover17p179 : Certified face17.2 face17.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover17p180 : Certified face17.2 face17.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover17p181 : Certified face17.2 face17.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover17d177 : Certified face17.2 face17.1 1 7 256 :=
  merge 1 7 256 cover17p178 cover17p179 cover17p180 cover17p181

private theorem cover17p182 : Certified face17.2 face17.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover17p183 : Certified face17.2 face17.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover17d171 : Certified face17.2 face17.1 1 3 128 :=
  merge 1 3 128 cover17d172 cover17d177 cover17p182 cover17p183

private theorem cover17p184 : Certified face17.2 face17.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover17p185 : Certified face17.2 face17.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover17d141 : Certified face17.2 face17.1 1 1 64 :=
  merge 1 1 64 cover17d142 cover17d171 cover17p184 cover17p185

private theorem cover17p186 : Certified face17.2 face17.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover17p187 : Certified face17.2 face17.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover17p188 : Certified face17.2 face17.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover17d140 : Certified face17.2 face17.1 1 1 32 :=
  merge 1 1 32 cover17d141 cover17p186 cover17p187 cover17p188

private theorem cover17p189 : Certified face17.2 face17.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover17p190 : Certified face17.2 face17.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover17p191 : Certified face17.2 face17.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover17d139 : Certified face17.2 face17.1 1 1 16 :=
  merge 1 1 16 cover17d140 cover17p189 cover17p190 cover17p191

private theorem cover17p192 : Certified face17.2 face17.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover17p193 : Certified face17.2 face17.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover17p194 : Certified face17.2 face17.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover17d138 : Certified face17.2 face17.1 1 1 8 :=
  merge 1 1 8 cover17d139 cover17p192 cover17p193 cover17p194

private theorem cover17p195 : Certified face17.2 face17.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover17p196 : Certified face17.2 face17.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover17p197 : Certified face17.2 face17.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover17d137 : Certified face17.2 face17.1 1 1 4 :=
  merge 1 1 4 cover17d138 cover17p195 cover17p196 cover17p197

private theorem cover17p198 : Certified face17.2 face17.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover17p199 : Certified face17.2 face17.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover17p200 : Certified face17.2 face17.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover17d136 : Certified face17.2 face17.1 1 1 2 :=
  merge 1 1 2 cover17d137 cover17p198 cover17p199 cover17p200

private theorem cover17d0 : Certified face17.2 face17.1 0 0 1 :=
  merge 0 0 1 cover17d1 cover17d70 cover17d119 cover17d136

theorem cover17 : Certified face17.2 face17.1 0 0 1 := cover17d0

end Page.Affine.Box
