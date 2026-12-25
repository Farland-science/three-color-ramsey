module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover22p2 : Certified face22.2 face22.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover22p3 : Certified face22.2 face22.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover22p4 : Certified face22.2 face22.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover22p6 : Certified face22.2 face22.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover22p7 : Certified face22.2 face22.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover22p8 : Certified face22.2 face22.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover22p10 : Certified face22.2 face22.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover22p12 : Certified face22.2 face22.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.box (-15) (-5) 64) (.box (-13) (-7) 64) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover22p13 : Certified face22.2 face22.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover22p14 : Certified face22.2 face22.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover22p15 : Certified face22.2 face22.1 (-5) (-1) 32 :=
  ⟨(.split (.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)) (.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.split (.box (-43) (-7) 256) (.box (-43) (-5) 256) (.box (-41) (-7) 256) (.box (-41) (-5) 256)) (.box (-21) (-1) 128)) (.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))) (.split (.split (.box (-39) (-7) 256) (.box (-39) (-5) 256) (.box (-37) (-7) 256) (.box (-37) (-5) 256)) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128))),by decide +kernel⟩

private theorem cover22d11 : Certified face22.2 face22.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover22p12 cover22p13 cover22p14 cover22p15

private theorem cover22p16 : Certified face22.2 face22.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover22p18 : Certified face22.2 face22.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover22p20 : Certified face22.2 face22.1 (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.box (-13) (-7) 128) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover22p21 : Certified face22.2 face22.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.split (.box (-31) (-3) 256) (.box (-31) (-1) 256) (.box (-29) (-3) 256) (.box (-29) (-1) 256)) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover22p22 : Certified face22.2 face22.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover22p24 : Certified face22.2 face22.1 (-11) (-3) 128 :=
  ⟨(.split (.box (-23) (-7) 256) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.box (-21) (-7) 256) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover22p25 : Certified face22.2 face22.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.split (.box (-43) (-7) 512) (.box (-43) (-5) 512) (.box (-41) (-7) 512) (.box (-41) (-5) 512)) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover22p26 : Certified face22.2 face22.1 (-9) (-3) 128 :=
  ⟨(.split (.box (-19) (-7) 256) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.box (-17) (-7) 256) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem cover22p27 : Certified face22.2 face22.1 (-9) (-1) 128 :=
  ⟨(.split (.split (.box (-39) (-7) 512) (.box (-39) (-5) 512) (.box (-37) (-7) 512) (.box (-37) (-5) 512)) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.split (.box (-35) (-3) 512) (.box (-35) (-1) 512) (.box (-33) (-3) 512) (.box (-33) (-1) 512))),by decide +kernel⟩

private theorem cover22d23 : Certified face22.2 face22.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover22p24 cover22p25 cover22p26 cover22p27

private theorem cover22d19 : Certified face22.2 face22.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover22p20 cover22p21 cover22p22 cover22d23

private theorem cover22p28 : Certified face22.2 face22.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover22p30 : Certified face22.2 face22.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover22p32 : Certified face22.2 face22.1 (-7) (-3) 128 :=
  ⟨(.split (.box (-15) (-7) 256) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.box (-13) (-7) 256) (.split (.box (-27) (-11) 512) (.box (-27) (-9) 512) (.box (-25) (-11) 512) (.box (-25) (-9) 512))),by decide +kernel⟩

private theorem cover22p33 : Certified face22.2 face22.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.split (.box (-31) (-3) 512) (.box (-31) (-1) 512) (.box (-29) (-3) 512) (.box (-29) (-1) 512)) (.split (.box (-27) (-7) 512) (.split (.box (-55) (-11) 1024) (.box (-55) (-9) 1024) (.box (-53) (-11) 1024) (.box (-53) (-9) 1024)) (.box (-25) (-7) 512) (.split (.box (-51) (-11) 1024) (.box (-51) (-9) 1024) (.box (-49) (-11) 1024) (.box (-49) (-9) 1024))) (.split (.box (-27) (-3) 512) (.box (-27) (-1) 512) (.box (-25) (-3) 512) (.box (-25) (-1) 512))),by decide +kernel⟩

private theorem cover22p34 : Certified face22.2 face22.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.box (-23) (-9) 512) (.box (-21) (-11) 512) (.box (-21) (-9) 512)) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover22p35 : Certified face22.2 face22.1 (-5) (-1) 128 :=
  ⟨(.split (.split (.box (-23) (-7) 512) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.box (-21) (-7) 512) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.box (-41) (-11) 1024) (.box (-41) (-9) 1024))) (.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)) (.split (.box (-19) (-7) 512) (.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.box (-37) (-11) 1024) (.box (-37) (-9) 1024)) (.box (-17) (-7) 512) (.split (.box (-35) (-11) 1024) (.box (-35) (-9) 1024) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))) (.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.split (.box (-35) (-7) 1024) (.box (-35) (-5) 1024) (.box (-33) (-7) 1024) (.box (-33) (-5) 1024)) (.box (-17) (-1) 512))),by decide +kernel⟩

private theorem cover22d31 : Certified face22.2 face22.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover22p32 cover22p33 cover22p34 cover22p35

private theorem cover22p36 : Certified face22.2 face22.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover22p38 : Certified face22.2 face22.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover22p40 : Certified face22.2 face22.1 (-7) (-3) 256 :=
  ⟨(.split (.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.box (-25) (-11) 1024) (.box (-25) (-9) 1024))),by decide +kernel⟩

private theorem cover22p41 : Certified face22.2 face22.1 (-7) (-1) 256 :=
  ⟨(.split (.split (.box (-31) (-7) 1024) (.box (-31) (-5) 1024) (.box (-29) (-7) 1024) (.box (-29) (-5) 1024)) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.box (-25) (-7) 1024) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover22p42 : Certified face22.2 face22.1 (-5) (-3) 256 :=
  ⟨(.split (.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)) (.split (.box (-23) (-11) 1024) (.box (-23) (-9) 1024) (.box (-21) (-11) 1024) (.box (-21) (-9) 1024)) (.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)) (.split (.box (-19) (-11) 1024) (.box (-19) (-9) 1024) (.box (-17) (-11) 1024) (.box (-17) (-9) 1024))),by decide +kernel⟩

private theorem cover22p43 : Certified face22.2 face22.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.box (-17) (-7) 1024) (.box (-17) (-5) 1024)) (.box (-9) (-1) 512)),by decide +kernel⟩

private theorem cover22d39 : Certified face22.2 face22.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover22p40 cover22p41 cover22p42 cover22p43

private theorem cover22p44 : Certified face22.2 face22.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover22p46 : Certified face22.2 face22.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.box (-15) (-9) 1024) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover22p47 : Certified face22.2 face22.1 (-3) (-1) 256 :=
  ⟨(.split (.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)) (.box (-7) (-1) 512) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem cover22p48 : Certified face22.2 face22.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover22p50 : Certified face22.2 face22.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.box (-5) (-5) 1024)),by decide +kernel⟩

private theorem cover22p51 : Certified face22.2 face22.1 (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.box (-19) (-9) 4096) (.box (-17) (-11) 4096) (.box (-17) (-9) 4096))) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.split (.box (-19) (-7) 4096) (.box (-19) (-5) 4096) (.box (-17) (-7) 4096) (.box (-17) (-5) 4096)) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover22p52 : Certified face22.2 face22.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.box (-3) (-5) 1024) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover22p54 : Certified face22.2 face22.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.split (.box (-31) (-19) 8192) (.box (-31) (-17) 8192) (.box (-29) (-19) 8192) (.box (-29) (-17) 8192)) (.box (-13) (-11) 4096) (.split (.box (-27) (-19) 8192) (.box (-27) (-17) 8192) (.box (-25) (-19) 8192) (.box (-25) (-17) 8192))) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover22p57 : Certified face22.2 face22.1 (-15) (-7) 4096 :=
  ⟨(.split (.box (-31) (-15) 8192) (.box (-31) (-13) 8192) (.box (-29) (-15) 8192) (.box (-29) (-13) 8192)),by decide +kernel⟩

private theorem cover22p58 : Certified face22.2 face22.1 (-15) (-5) 4096 :=
  ⟨(.box (-15) (-5) 4096),by decide +kernel⟩

private theorem cover22p59 : Certified face22.2 face22.1 (-13) (-7) 4096 :=
  ⟨(.split (.split (.box (-55) (-31) 16384) (.box (-55) (-29) 16384) (.box (-53) (-31) 16384) (.box (-53) (-29) 16384)) (.split (.box (-55) (-27) 16384) (.box (-55) (-25) 16384) (.box (-53) (-27) 16384) (.box (-53) (-25) 16384)) (.split (.box (-51) (-31) 16384) (.box (-51) (-29) 16384) (.box (-49) (-31) 16384) (.box (-49) (-29) 16384)) (.split (.split (.box (-103) (-55) 32768) (.box (-103) (-53) 32768) (.box (-101) (-55) 32768) (.box (-101) (-53) 32768)) (.box (-51) (-25) 16384) (.box (-49) (-27) 16384) (.split (.box (-99) (-51) 32768) (.box (-99) (-49) 32768) (.box (-97) (-51) 32768) (.box (-97) (-49) 32768)))),by decide +kernel⟩

private theorem cover22p60 : Certified face22.2 face22.1 (-13) (-5) 4096 :=
  ⟨(.split (.box (-27) (-11) 8192) (.box (-27) (-9) 8192) (.split (.box (-51) (-23) 16384) (.box (-51) (-21) 16384) (.split (.box (-99) (-47) 32768) (.box (-99) (-45) 32768) (.box (-97) (-47) 32768) (.box (-97) (-45) 32768)) (.box (-49) (-21) 16384)) (.box (-25) (-9) 8192)),by decide +kernel⟩

private theorem cover22d56 : Certified face22.2 face22.1 (-7) (-3) 2048 :=
  merge (-7) (-3) 2048 cover22p57 cover22p58 cover22p59 cover22p60

private theorem cover22p61 : Certified face22.2 face22.1 (-7) (-1) 2048 :=
  ⟨(.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)),by decide +kernel⟩

private theorem cover22p62 : Certified face22.2 face22.1 (-5) (-3) 2048 :=
  ⟨(.split (.split (.box (-23) (-15) 8192) (.split (.box (-47) (-27) 16384) (.box (-47) (-25) 16384) (.box (-45) (-27) 16384) (.box (-45) (-25) 16384)) (.box (-21) (-15) 8192) (.box (-21) (-13) 8192)) (.split (.split (.split (.box (-95) (-47) 32768) (.box (-95) (-45) 32768) (.box (-93) (-47) 32768) (.box (-93) (-45) 32768)) (.split (.box (-95) (-43) 32768) (.box (-95) (-41) 32768) (.box (-93) (-43) 32768) (.box (-93) (-41) 32768)) (.box (-45) (-23) 16384) (.box (-45) (-21) 16384)) (.split (.box (-47) (-19) 16384) (.box (-47) (-17) 16384) (.split (.box (-91) (-39) 32768) (.box (-91) (-37) 32768) (.box (-89) (-39) 32768) (.box (-89) (-37) 32768)) (.box (-45) (-17) 16384)) (.box (-21) (-11) 8192) (.split (.box (-43) (-19) 16384) (.box (-43) (-17) 16384) (.box (-41) (-19) 16384) (.box (-41) (-17) 16384))) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)),by decide +kernel⟩

private theorem cover22p63 : Certified face22.2 face22.1 (-5) (-1) 2048 :=
  ⟨(.split (.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.split (.box (-43) (-15) 16384) (.box (-43) (-13) 16384) (.box (-41) (-15) 16384) (.box (-41) (-13) 16384)) (.box (-21) (-5) 8192)) (.split (.box (-23) (-3) 8192) (.box (-23) (-1) 8192) (.box (-21) (-3) 8192) (.box (-21) (-1) 8192)) (.split (.box (-19) (-7) 8192) (.split (.box (-39) (-11) 16384) (.box (-39) (-9) 16384) (.box (-37) (-11) 16384) (.box (-37) (-9) 16384)) (.box (-17) (-7) 8192) (.box (-17) (-5) 8192)) (.split (.split (.box (-39) (-7) 16384) (.box (-39) (-5) 16384) (.box (-37) (-7) 16384) (.box (-37) (-5) 16384)) (.box (-19) (-1) 8192) (.box (-17) (-3) 8192) (.split (.box (-35) (-3) 16384) (.box (-35) (-1) 16384) (.box (-33) (-3) 16384) (.box (-33) (-1) 16384)))),by decide +kernel⟩

private theorem cover22d55 : Certified face22.2 face22.1 (-3) (-1) 1024 :=
  merge (-3) (-1) 1024 cover22d56 cover22p61 cover22p62 cover22p63

private theorem cover22p64 : Certified face22.2 face22.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover22p65 : Certified face22.2 face22.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.split (.box (-15) (-3) 8192) (.box (-15) (-1) 8192) (.box (-13) (-3) 8192) (.box (-13) (-1) 8192)) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover22d53 : Certified face22.2 face22.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover22p54 cover22d55 cover22p64 cover22p65

private theorem cover22d49 : Certified face22.2 face22.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover22p50 cover22p51 cover22p52 cover22d53

private theorem cover22d45 : Certified face22.2 face22.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover22p46 cover22p47 cover22p48 cover22d49

private theorem cover22d37 : Certified face22.2 face22.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover22p38 cover22d39 cover22p44 cover22d45

private theorem cover22d29 : Certified face22.2 face22.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover22p30 cover22d31 cover22p36 cover22d37

private theorem cover22d17 : Certified face22.2 face22.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover22p18 cover22d19 cover22p28 cover22d29

private theorem cover22d9 : Certified face22.2 face22.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover22p10 cover22d11 cover22p16 cover22d17

private theorem cover22d5 : Certified face22.2 face22.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover22p6 cover22p7 cover22p8 cover22d9

private theorem cover22d1 : Certified face22.2 face22.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover22p2 cover22p3 cover22p4 cover22d5

private theorem cover22p67 : Certified face22.2 face22.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover22p68 : Certified face22.2 face22.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover22p70 : Certified face22.2 face22.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.box (-5) 1 16) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover22p71 : Certified face22.2 face22.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover22p73 : Certified face22.2 face22.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover22p74 : Certified face22.2 face22.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover22p76 : Certified face22.2 face22.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.box (-11) 3 128) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover22p77 : Certified face22.2 face22.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover22p79 : Certified face22.2 face22.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)) (.split (.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)) (.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.box (-17) 3 512)) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))) (.split (.box (-11) 5 256) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.box (-9) 7 256))),by decide +kernel⟩

private theorem cover22p80 : Certified face22.2 face22.1 (-3) 3 64 :=
  ⟨(.box (-3) 3 64),by decide +kernel⟩

private theorem cover22p82 : Certified face22.2 face22.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.split (.box (-15) 5 512) (.box (-15) 7 512) (.split (.box (-27) 9 1024) (.box (-27) 11 1024) (.box (-25) 9 1024) (.box (-25) 11 1024)) (.box (-13) 7 512)) (.split (.box (-11) 1 512) (.split (.box (-23) 5 1024) (.box (-23) 7 1024) (.box (-21) 5 1024) (.box (-21) 7 1024)) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.split (.box (-23) 9 1024) (.box (-23) 11 1024) (.box (-21) 9 1024) (.box (-21) 11 1024)) (.box (-11) 7 512) (.split (.box (-19) 9 1024) (.box (-19) 11 1024) (.box (-17) 9 1024) (.box (-17) 11 1024)) (.box (-9) 7 512))),by decide +kernel⟩

private theorem cover22p83 : Certified face22.2 face22.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.box (-7) 7 256) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.box (-5) 7 256)),by decide +kernel⟩

private theorem cover22p85 : Certified face22.2 face22.1 (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.box (-5) 3 512)),by decide +kernel⟩

private theorem cover22p86 : Certified face22.2 face22.1 (-3) 3 256 :=
  ⟨(.split (.split (.box (-15) 9 1024) (.box (-15) 11 1024) (.box (-13) 9 1024) (.box (-13) 11 1024)) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem cover22p88 : Certified face22.2 face22.1 (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem cover22p89 : Certified face22.2 face22.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover22p91 : Certified face22.2 face22.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.split (.box (-19) 1 8192) (.box (-19) 3 8192) (.split (.box (-35) 1 16384) (.box (-35) 3 16384) (.box (-33) 1 16384) (.box (-33) 3 16384)) (.box (-17) 3 8192)) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem cover22p92 : Certified face22.2 face22.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover22p94 : Certified face22.2 face22.1 (-3) 1 2048 :=
  ⟨(.split (.split (.split (.box (-31) 1 16384) (.box (-31) 3 16384) (.box (-29) 1 16384) (.box (-29) 3 16384)) (.split (.box (-31) 5 16384) (.box (-31) 7 16384) (.box (-29) 5 16384) (.box (-29) 7 16384)) (.box (-13) 1 8192) (.box (-13) 3 8192)) (.split (.split (.box (-31) 9 16384) (.box (-31) 11 16384) (.box (-29) 9 16384) (.box (-29) 11 16384)) (.box (-15) 7 8192) (.split (.box (-27) 9 16384) (.box (-27) 11 16384) (.box (-25) 9 16384) (.box (-25) 11 16384)) (.split (.box (-27) 13 16384) (.box (-27) 15 16384) (.box (-25) 13 16384) (.box (-25) 15 16384))) (.box (-5) 1 4096) (.split (.box (-11) 5 8192) (.box (-11) 7 8192) (.box (-9) 5 8192) (.box (-9) 7 8192))),by decide +kernel⟩

private theorem cover22p95 : Certified face22.2 face22.1 (-3) 3 2048 :=
  ⟨(.split (.split (.box (-15) 9 8192) (.box (-15) 11 8192) (.split (.box (-27) 17 16384) (.box (-27) 19 16384) (.box (-25) 17 16384) (.box (-25) 19 16384)) (.box (-13) 11 8192)) (.box (-7) 7 4096) (.split (.split (.box (-23) 17 16384) (.box (-23) 19 16384) (.box (-21) 17 16384) (.box (-21) 19 16384)) (.split (.box (-23) 21 16384) (.box (-23) 23 16384) (.box (-21) 21 16384) (.box (-21) 23 16384)) (.box (-9) 9 8192) (.split (.box (-19) 21 16384) (.box (-19) 23 16384) (.box (-17) 21 16384) (.box (-17) 23 16384))) (.split (.box (-11) 13 8192) (.box (-11) 15 8192) (.split (.box (-19) 25 16384) (.box (-19) 27 16384) (.box (-17) 25 16384) (.box (-17) 27 16384)) (.split (.box (-19) 29 16384) (.box (-19) 31 16384) (.box (-17) 29 16384) (.box (-17) 31 16384)))),by decide +kernel⟩

private theorem cover22p96 : Certified face22.2 face22.1 (-1) 1 2048 :=
  ⟨(.split (.box (-3) 1 4096) (.box (-3) 3 4096) (.box (-1) 1 4096) (.box (-1) 3 4096)),by decide +kernel⟩

private theorem cover22p97 : Certified face22.2 face22.1 (-1) 3 2048 :=
  ⟨(.split (.box (-3) 5 4096) (.split (.box (-7) 13 8192) (.box (-7) 15 8192) (.box (-5) 13 8192) (.box (-5) 15 8192)) (.box (-1) 5 4096) (.box (-1) 7 4096)),by decide +kernel⟩

private theorem cover22d93 : Certified face22.2 face22.1 (-1) 1 1024 :=
  merge (-1) 1 1024 cover22p94 cover22p95 cover22p96 cover22p97

private theorem cover22p99 : Certified face22.2 face22.1 (-3) 5 2048 :=
  ⟨(.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.split (.box (-11) 17 8192) (.box (-11) 19 8192) (.box (-9) 17 8192) (.box (-9) 19 8192)) (.box (-5) 11 4096)),by decide +kernel⟩

private theorem cover22p100 : Certified face22.2 face22.1 (-3) 7 2048 :=
  ⟨(.box (-3) 7 2048),by decide +kernel⟩

private theorem cover22p101 : Certified face22.2 face22.1 (-1) 5 2048 :=
  ⟨(.split (.split (.split (.box (-15) 33 16384) (.box (-15) 35 16384) (.box (-13) 33 16384) (.box (-13) 35 16384)) (.box (-7) 19 8192) (.box (-5) 17 8192) (.box (-5) 19 8192)) (.split (.box (-7) 21 8192) (.box (-7) 23 8192) (.box (-5) 21 8192) (.box (-5) 23 8192)) (.box (-1) 9 4096) (.split (.box (-3) 21 8192) (.box (-3) 23 8192) (.box (-1) 21 8192) (.box (-1) 23 8192))),by decide +kernel⟩

private theorem cover22p102 : Certified face22.2 face22.1 (-1) 7 2048 :=
  ⟨(.split (.split (.box (-7) 25 8192) (.box (-7) 27 8192) (.box (-5) 25 8192) (.box (-5) 27 8192)) (.box (-3) 15 4096) (.split (.box (-3) 25 8192) (.box (-3) 27 8192) (.box (-1) 25 8192) (.box (-1) 27 8192)) (.split (.box (-3) 29 8192) (.box (-3) 31 8192) (.box (-1) 29 8192) (.box (-1) 31 8192))),by decide +kernel⟩

private theorem cover22d98 : Certified face22.2 face22.1 (-1) 3 1024 :=
  merge (-1) 3 1024 cover22p99 cover22p100 cover22p101 cover22p102

private theorem cover22d90 : Certified face22.2 face22.1 (-1) 1 512 :=
  merge (-1) 1 512 cover22p91 cover22p92 cover22d93 cover22d98

private theorem cover22p103 : Certified face22.2 face22.1 (-1) 3 512 :=
  ⟨(.split (.box (-3) 5 1024) (.box (-3) 7 1024) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.split (.box (-3) 33 8192) (.box (-3) 35 8192) (.box (-1) 33 8192) (.box (-1) 35 8192)) (.split (.box (-3) 37 8192) (.box (-3) 39 8192) (.box (-1) 37 8192) (.box (-1) 39 8192))) (.split (.box (-3) 21 4096) (.box (-3) 23 4096) (.box (-1) 21 4096) (.box (-1) 23 4096))) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover22d87 : Certified face22.2 face22.1 (-1) 1 256 :=
  merge (-1) 1 256 cover22p88 cover22p89 cover22d90 cover22p103

private theorem cover22p104 : Certified face22.2 face22.1 (-1) 3 256 :=
  ⟨(.split (.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)) (.box (-3) 7 512) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover22d84 : Certified face22.2 face22.1 (-1) 1 128 :=
  merge (-1) 1 128 cover22p85 cover22p86 cover22d87 cover22p104

private theorem cover22p105 : Certified face22.2 face22.1 (-1) 3 128 :=
  ⟨(.split (.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)) (.box (-3) 7 256) (.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))) (.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024)))),by decide +kernel⟩

private theorem cover22d81 : Certified face22.2 face22.1 (-1) 1 64 :=
  merge (-1) 1 64 cover22p82 cover22p83 cover22d84 cover22p105

private theorem cover22p106 : Certified face22.2 face22.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover22d78 : Certified face22.2 face22.1 (-1) 1 32 :=
  merge (-1) 1 32 cover22p79 cover22p80 cover22d81 cover22p106

private theorem cover22p107 : Certified face22.2 face22.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover22d75 : Certified face22.2 face22.1 (-1) 1 16 :=
  merge (-1) 1 16 cover22p76 cover22p77 cover22d78 cover22p107

private theorem cover22p108 : Certified face22.2 face22.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover22d72 : Certified face22.2 face22.1 (-1) 1 8 :=
  merge (-1) 1 8 cover22p73 cover22p74 cover22d75 cover22p108

private theorem cover22p109 : Certified face22.2 face22.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover22d69 : Certified face22.2 face22.1 (-1) 1 4 :=
  merge (-1) 1 4 cover22p70 cover22p71 cover22d72 cover22p109

private theorem cover22p110 : Certified face22.2 face22.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover22d66 : Certified face22.2 face22.1 (-1) 1 2 :=
  merge (-1) 1 2 cover22p67 cover22p68 cover22d69 cover22p110

private theorem cover22p112 : Certified face22.2 face22.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover22p114 : Certified face22.2 face22.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover22p116 : Certified face22.2 face22.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover22p118 : Certified face22.2 face22.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover22p119 : Certified face22.2 face22.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover22p120 : Certified face22.2 face22.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover22p121 : Certified face22.2 face22.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover22d117 : Certified face22.2 face22.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover22p118 cover22p119 cover22p120 cover22p121

private theorem cover22p122 : Certified face22.2 face22.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover22p123 : Certified face22.2 face22.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover22d115 : Certified face22.2 face22.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover22p116 cover22d117 cover22p122 cover22p123

private theorem cover22p124 : Certified face22.2 face22.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover22p125 : Certified face22.2 face22.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover22d113 : Certified face22.2 face22.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover22p114 cover22d115 cover22p124 cover22p125

private theorem cover22p126 : Certified face22.2 face22.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover22p127 : Certified face22.2 face22.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover22d111 : Certified face22.2 face22.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover22p112 cover22d113 cover22p126 cover22p127

private theorem cover22p136 : Certified face22.2 face22.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)) (.split (.box 1 13 4096) (.split (.box 1 29 8192) (.box 1 31 8192) (.box 3 29 8192) (.box 3 31 8192)) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover22p139 : Certified face22.2 face22.1 1 9 2048 :=
  ⟨(.split (.split (.box 1 33 8192) (.box 1 35 8192) (.box 3 33 8192) (.box 3 35 8192)) (.split (.box 1 37 8192) (.box 1 39 8192) (.box 3 37 8192) (.box 3 39 8192)) (.box 3 17 4096) (.box 3 19 4096)),by decide +kernel⟩

private theorem cover22p140 : Certified face22.2 face22.1 1 11 2048 :=
  ⟨(.split (.split (.box 1 41 8192) (.box 1 43 8192) (.box 3 41 8192) (.box 3 43 8192)) (.split (.box 1 45 8192) (.box 1 47 8192) (.box 3 45 8192) (.box 3 47 8192)) (.split (.box 5 41 8192) (.box 5 43 8192) (.box 7 41 8192) (.box 7 43 8192)) (.split (.box 5 45 8192) (.box 5 47 8192) (.box 7 45 8192) (.box 7 47 8192))),by decide +kernel⟩

private theorem cover22p141 : Certified face22.2 face22.1 3 9 2048 :=
  ⟨(.split (.box 5 17 4096) (.box 5 19 4096) (.box 7 17 4096) (.box 7 19 4096)),by decide +kernel⟩

private theorem cover22p142 : Certified face22.2 face22.1 3 11 2048 :=
  ⟨(.split (.box 5 21 4096) (.box 5 23 4096) (.box 7 21 4096) (.box 7 23 4096)),by decide +kernel⟩

private theorem cover22d138 : Certified face22.2 face22.1 1 5 1024 :=
  merge 1 5 1024 cover22p139 cover22p140 cover22p141 cover22p142

private theorem cover22p144 : Certified face22.2 face22.1 1 13 2048 :=
  ⟨(.split (.split (.box 1 49 8192) (.box 1 51 8192) (.box 3 49 8192) (.box 3 51 8192)) (.split (.box 1 53 8192) (.box 1 55 8192) (.box 3 53 8192) (.box 3 55 8192)) (.split (.box 5 49 8192) (.box 5 51 8192) (.box 7 49 8192) (.box 7 51 8192)) (.split (.box 5 53 8192) (.box 5 55 8192) (.box 7 53 8192) (.box 7 55 8192))),by decide +kernel⟩

private theorem cover22p145 : Certified face22.2 face22.1 1 15 2048 :=
  ⟨(.split (.box 1 29 4096) (.box 1 31 4096) (.split (.box 5 57 8192) (.box 5 59 8192) (.box 7 57 8192) (.box 7 59 8192)) (.split (.box 5 61 8192) (.box 5 63 8192) (.box 7 61 8192) (.box 7 63 8192))),by decide +kernel⟩

private theorem cover22p146 : Certified face22.2 face22.1 3 13 2048 :=
  ⟨(.split (.box 5 25 4096) (.box 5 27 4096) (.box 7 25 4096) (.box 7 27 4096)),by decide +kernel⟩

private theorem cover22p147 : Certified face22.2 face22.1 3 15 2048 :=
  ⟨(.split (.split (.box 9 57 8192) (.box 9 59 8192) (.box 11 57 8192) (.box 11 59 8192)) (.split (.box 9 61 8192) (.box 9 63 8192) (.box 11 61 8192) (.box 11 63 8192)) (.box 7 29 4096) (.box 7 31 4096)),by decide +kernel⟩

private theorem cover22d143 : Certified face22.2 face22.1 1 7 1024 :=
  merge 1 7 1024 cover22p144 cover22p145 cover22p146 cover22p147

private theorem cover22p148 : Certified face22.2 face22.1 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem cover22p149 : Certified face22.2 face22.1 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem cover22d137 : Certified face22.2 face22.1 1 3 512 :=
  merge 1 3 512 cover22d138 cover22d143 cover22p148 cover22p149

private theorem cover22p150 : Certified face22.2 face22.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover22p151 : Certified face22.2 face22.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover22d135 : Certified face22.2 face22.1 1 1 256 :=
  merge 1 1 256 cover22p136 cover22d137 cover22p150 cover22p151

private theorem cover22p154 : Certified face22.2 face22.1 1 9 1024 :=
  ⟨(.split (.split (.box 1 33 4096) (.box 1 35 4096) (.box 3 33 4096) (.box 3 35 4096)) (.split (.box 1 37 4096) (.box 1 39 4096) (.box 3 37 4096) (.box 3 39 4096)) (.split (.split (.box 9 65 8192) (.box 9 67 8192) (.box 11 65 8192) (.box 11 67 8192)) (.box 5 35 4096) (.box 7 33 4096) (.box 7 35 4096)) (.split (.box 5 37 4096) (.box 5 39 4096) (.box 7 37 4096) (.box 7 39 4096))),by decide +kernel⟩

private theorem cover22p155 : Certified face22.2 face22.1 1 11 1024 :=
  ⟨(.split (.split (.box 1 41 4096) (.box 1 43 4096) (.box 3 41 4096) (.box 3 43 4096)) (.box 1 23 2048) (.split (.box 5 41 4096) (.box 5 43 4096) (.box 7 41 4096) (.box 7 43 4096)) (.split (.box 5 45 4096) (.box 5 47 4096) (.box 7 45 4096) (.box 7 47 4096))),by decide +kernel⟩

private theorem cover22p156 : Certified face22.2 face22.1 3 9 1024 :=
  ⟨(.split (.split (.box 9 33 4096) (.box 9 35 4096) (.box 11 33 4096) (.box 11 35 4096)) (.split (.box 9 37 4096) (.box 9 39 4096) (.box 11 37 4096) (.box 11 39 4096)) (.box 7 17 2048) (.box 7 19 2048)),by decide +kernel⟩

private theorem cover22p157 : Certified face22.2 face22.1 3 11 1024 :=
  ⟨(.split (.split (.box 9 41 4096) (.box 9 43 4096) (.box 11 41 4096) (.box 11 43 4096)) (.split (.box 9 45 4096) (.box 9 47 4096) (.box 11 45 4096) (.box 11 47 4096)) (.box 7 21 2048) (.box 7 23 2048)),by decide +kernel⟩

private theorem cover22d153 : Certified face22.2 face22.1 1 5 512 :=
  merge 1 5 512 cover22p154 cover22p155 cover22p156 cover22p157

private theorem cover22p158 : Certified face22.2 face22.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.split (.box 5 49 4096) (.box 5 51 4096) (.box 7 49 4096) (.box 7 51 4096)) (.split (.box 5 53 4096) (.box 5 55 4096) (.box 7 53 4096) (.box 7 55 4096))) (.split (.box 1 29 2048) (.box 1 31 2048) (.split (.box 5 57 4096) (.box 5 59 4096) (.box 7 57 4096) (.box 7 59 4096)) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover22p159 : Certified face22.2 face22.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover22p160 : Certified face22.2 face22.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover22d152 : Certified face22.2 face22.1 1 3 256 :=
  merge 1 3 256 cover22d153 cover22p158 cover22p159 cover22p160

private theorem cover22p161 : Certified face22.2 face22.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover22p162 : Certified face22.2 face22.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover22d134 : Certified face22.2 face22.1 1 1 128 :=
  merge 1 1 128 cover22d135 cover22d152 cover22p161 cover22p162

private theorem cover22p165 : Certified face22.2 face22.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover22p166 : Certified face22.2 face22.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover22p167 : Certified face22.2 face22.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover22p168 : Certified face22.2 face22.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.split (.box 9 45 2048) (.box 9 47 2048) (.box 11 45 2048) (.box 11 47 2048)) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover22d164 : Certified face22.2 face22.1 1 5 256 :=
  merge 1 5 256 cover22p165 cover22p166 cover22p167 cover22p168

private theorem cover22p170 : Certified face22.2 face22.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover22p171 : Certified face22.2 face22.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover22p172 : Certified face22.2 face22.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover22p173 : Certified face22.2 face22.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover22d169 : Certified face22.2 face22.1 1 7 256 :=
  merge 1 7 256 cover22p170 cover22p171 cover22p172 cover22p173

private theorem cover22p174 : Certified face22.2 face22.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover22p175 : Certified face22.2 face22.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover22d163 : Certified face22.2 face22.1 1 3 128 :=
  merge 1 3 128 cover22d164 cover22d169 cover22p174 cover22p175

private theorem cover22p176 : Certified face22.2 face22.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover22p177 : Certified face22.2 face22.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover22d133 : Certified face22.2 face22.1 1 1 64 :=
  merge 1 1 64 cover22d134 cover22d163 cover22p176 cover22p177

private theorem cover22p178 : Certified face22.2 face22.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover22p179 : Certified face22.2 face22.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover22p180 : Certified face22.2 face22.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover22d132 : Certified face22.2 face22.1 1 1 32 :=
  merge 1 1 32 cover22d133 cover22p178 cover22p179 cover22p180

private theorem cover22p181 : Certified face22.2 face22.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover22p182 : Certified face22.2 face22.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover22p183 : Certified face22.2 face22.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover22d131 : Certified face22.2 face22.1 1 1 16 :=
  merge 1 1 16 cover22d132 cover22p181 cover22p182 cover22p183

private theorem cover22p184 : Certified face22.2 face22.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover22p185 : Certified face22.2 face22.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover22p186 : Certified face22.2 face22.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover22d130 : Certified face22.2 face22.1 1 1 8 :=
  merge 1 1 8 cover22d131 cover22p184 cover22p185 cover22p186

private theorem cover22p187 : Certified face22.2 face22.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover22p188 : Certified face22.2 face22.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover22p189 : Certified face22.2 face22.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover22d129 : Certified face22.2 face22.1 1 1 4 :=
  merge 1 1 4 cover22d130 cover22p187 cover22p188 cover22p189

private theorem cover22p190 : Certified face22.2 face22.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover22p191 : Certified face22.2 face22.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover22p192 : Certified face22.2 face22.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover22d128 : Certified face22.2 face22.1 1 1 2 :=
  merge 1 1 2 cover22d129 cover22p190 cover22p191 cover22p192

private theorem cover22d0 : Certified face22.2 face22.1 0 0 1 :=
  merge 0 0 1 cover22d1 cover22d66 cover22d111 cover22d128

theorem cover22 : Certified face22.2 face22.1 0 0 1 := cover22d0

end Page.Affine.Box
