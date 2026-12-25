module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover13p2 : Certified face13.2 face13.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover13p3 : Certified face13.2 face13.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover13p4 : Certified face13.2 face13.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover13p6 : Certified face13.2 face13.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover13p7 : Certified face13.2 face13.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover13p8 : Certified face13.2 face13.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.box (-7) (-9) 32) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover13p10 : Certified face13.2 face13.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover13p12 : Certified face13.2 face13.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.split (.box (-27) (-15) 128) (.box (-27) (-13) 128) (.box (-25) (-15) 128) (.box (-25) (-13) 128)) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover13p13 : Certified face13.2 face13.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover13p14 : Certified face13.2 face13.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover13p16 : Certified face13.2 face13.1 (-11) (-3) 64 :=
  ⟨(.split (.split (.box (-47) (-15) 256) (.box (-47) (-13) 256) (.box (-45) (-15) 256) (.box (-45) (-13) 256)) (.box (-23) (-5) 128) (.split (.box (-43) (-15) 256) (.box (-43) (-13) 256) (.box (-41) (-15) 256) (.box (-41) (-13) 256)) (.box (-21) (-5) 128)),by decide +kernel⟩

private theorem cover13p17 : Certified face13.2 face13.1 (-11) (-1) 64 :=
  ⟨(.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem cover13p18 : Certified face13.2 face13.1 (-9) (-3) 64 :=
  ⟨(.split (.split (.box (-39) (-15) 256) (.box (-39) (-13) 256) (.box (-37) (-15) 256) (.box (-37) (-13) 256)) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.split (.box (-35) (-15) 256) (.box (-35) (-13) 256) (.box (-33) (-15) 256) (.box (-33) (-13) 256)) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))),by decide +kernel⟩

private theorem cover13p19 : Certified face13.2 face13.1 (-9) (-1) 64 :=
  ⟨(.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128)),by decide +kernel⟩

private theorem cover13d15 : Certified face13.2 face13.1 (-5) (-1) 32 :=
  merge (-5) (-1) 32 cover13p16 cover13p17 cover13p18 cover13p19

private theorem cover13d11 : Certified face13.2 face13.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover13p12 cover13p13 cover13p14 cover13d15

private theorem cover13p20 : Certified face13.2 face13.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.box (-7) (-9) 64) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover13p22 : Certified face13.2 face13.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover13p24 : Certified face13.2 face13.1 (-7) (-3) 64 :=
  ⟨(.split (.split (.box (-31) (-15) 256) (.box (-31) (-13) 256) (.box (-29) (-15) 256) (.box (-29) (-13) 256)) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover13p25 : Certified face13.2 face13.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.split (.box (-51) (-15) 512) (.box (-51) (-13) 512) (.box (-49) (-15) 512) (.box (-49) (-13) 512)) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover13p26 : Certified face13.2 face13.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover13p28 : Certified face13.2 face13.1 (-11) (-3) 128 :=
  ⟨(.split (.split (.box (-47) (-15) 512) (.box (-47) (-13) 512) (.box (-45) (-15) 512) (.box (-45) (-13) 512)) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.split (.box (-43) (-15) 512) (.box (-43) (-13) 512) (.box (-41) (-15) 512) (.box (-41) (-13) 512)) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover13p29 : Certified face13.2 face13.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover13p31 : Certified face13.2 face13.1 (-19) (-7) 256 :=
  ⟨(.split (.box (-39) (-15) 512) (.box (-39) (-13) 512) (.box (-37) (-15) 512) (.box (-37) (-13) 512)),by decide +kernel⟩

private theorem cover13p32 : Certified face13.2 face13.1 (-19) (-5) 256 :=
  ⟨(.split (.split (.box (-79) (-23) 1024) (.box (-79) (-21) 1024) (.box (-77) (-23) 1024) (.box (-77) (-21) 1024)) (.box (-39) (-9) 512) (.split (.box (-75) (-23) 1024) (.box (-75) (-21) 1024) (.box (-73) (-23) 1024) (.box (-73) (-21) 1024)) (.split (.box (-75) (-19) 1024) (.box (-75) (-17) 1024) (.box (-73) (-19) 1024) (.box (-73) (-17) 1024))),by decide +kernel⟩

private theorem cover13p33 : Certified face13.2 face13.1 (-17) (-7) 256 :=
  ⟨(.split (.box (-35) (-15) 512) (.box (-35) (-13) 512) (.box (-33) (-15) 512) (.box (-33) (-13) 512)),by decide +kernel⟩

private theorem cover13p34 : Certified face13.2 face13.1 (-17) (-5) 256 :=
  ⟨(.split (.split (.box (-71) (-23) 1024) (.box (-71) (-21) 1024) (.box (-69) (-23) 1024) (.box (-69) (-21) 1024)) (.split (.box (-71) (-19) 1024) (.box (-71) (-17) 1024) (.box (-69) (-19) 1024) (.box (-69) (-17) 1024)) (.split (.box (-67) (-23) 1024) (.box (-67) (-21) 1024) (.box (-65) (-23) 1024) (.box (-65) (-21) 1024)) (.split (.box (-67) (-19) 1024) (.box (-67) (-17) 1024) (.box (-65) (-19) 1024) (.box (-65) (-17) 1024))),by decide +kernel⟩

private theorem cover13d30 : Certified face13.2 face13.1 (-9) (-3) 128 :=
  merge (-9) (-3) 128 cover13p31 cover13p32 cover13p33 cover13p34

private theorem cover13p35 : Certified face13.2 face13.1 (-9) (-1) 128 :=
  ⟨(.split (.split (.box (-39) (-7) 512) (.box (-39) (-5) 512) (.box (-37) (-7) 512) (.box (-37) (-5) 512)) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem cover13d27 : Certified face13.2 face13.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover13p28 cover13p29 cover13d30 cover13p35

private theorem cover13d23 : Certified face13.2 face13.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover13p24 cover13p25 cover13p26 cover13d27

private theorem cover13p36 : Certified face13.2 face13.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover13p38 : Certified face13.2 face13.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover13p41 : Certified face13.2 face13.1 (-15) (-7) 256 :=
  ⟨(.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)),by decide +kernel⟩

private theorem cover13p42 : Certified face13.2 face13.1 (-15) (-5) 256 :=
  ⟨(.split (.split (.box (-63) (-23) 1024) (.box (-63) (-21) 1024) (.box (-61) (-23) 1024) (.box (-61) (-21) 1024)) (.split (.box (-63) (-19) 1024) (.box (-63) (-17) 1024) (.box (-61) (-19) 1024) (.box (-61) (-17) 1024)) (.box (-29) (-11) 512) (.split (.box (-59) (-19) 1024) (.split (.box (-119) (-35) 2048) (.box (-119) (-33) 2048) (.box (-117) (-35) 2048) (.box (-117) (-33) 2048)) (.box (-57) (-19) 1024) (.split (.box (-115) (-35) 2048) (.box (-115) (-33) 2048) (.box (-113) (-35) 2048) (.split (.box (-227) (-67) 4096) (.box (-227) (-65) 4096) (.box (-225) (-67) 4096) (.box (-225) (-65) 4096))))),by decide +kernel⟩

private theorem cover13p43 : Certified face13.2 face13.1 (-13) (-7) 256 :=
  ⟨(.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)),by decide +kernel⟩

private theorem cover13p44 : Certified face13.2 face13.1 (-13) (-5) 256 :=
  ⟨(.split (.box (-27) (-11) 512) (.split (.box (-55) (-19) 1024) (.split (.box (-111) (-35) 2048) (.split (.box (-223) (-67) 4096) (.box (-223) (-65) 4096) (.box (-221) (-67) 4096) (.box (-221) (-65) 4096)) (.box (-109) (-35) 2048) (.split (.box (-219) (-67) 4096) (.box (-219) (-65) 4096) (.box (-217) (-67) 4096) (.box (-217) (-65) 4096))) (.box (-53) (-19) 1024) (.split (.box (-107) (-35) 2048) (.box (-107) (-33) 2048) (.box (-105) (-35) 2048) (.box (-105) (-33) 2048))) (.box (-25) (-11) 512) (.split (.box (-51) (-19) 1024) (.split (.box (-103) (-35) 2048) (.box (-103) (-33) 2048) (.box (-101) (-35) 2048) (.box (-101) (-33) 2048)) (.box (-49) (-19) 1024) (.split (.box (-99) (-35) 2048) (.box (-99) (-33) 2048) (.box (-97) (-35) 2048) (.box (-97) (-33) 2048)))),by decide +kernel⟩

private theorem cover13d40 : Certified face13.2 face13.1 (-7) (-3) 128 :=
  merge (-7) (-3) 128 cover13p41 cover13p42 cover13p43 cover13p44

private theorem cover13p46 : Certified face13.2 face13.1 (-15) (-3) 256 :=
  ⟨(.split (.split (.box (-63) (-15) 1024) (.box (-63) (-13) 1024) (.box (-61) (-15) 1024) (.box (-61) (-13) 1024)) (.box (-31) (-5) 512) (.split (.split (.box (-119) (-31) 2048) (.box (-119) (-29) 2048) (.box (-117) (-31) 2048) (.box (-117) (-29) 2048)) (.box (-59) (-13) 1024) (.split (.box (-115) (-31) 2048) (.box (-115) (-29) 2048) (.box (-113) (-31) 2048) (.box (-113) (-29) 2048)) (.box (-57) (-13) 1024)) (.box (-29) (-5) 512)),by decide +kernel⟩

private theorem cover13p47 : Certified face13.2 face13.1 (-15) (-1) 256 :=
  ⟨(.box (-15) (-1) 256),by decide +kernel⟩

private theorem cover13p49 : Certified face13.2 face13.1 (-27) (-7) 512 :=
  ⟨(.split (.split (.split (.box (-223) (-63) 4096) (.box (-223) (-61) 4096) (.box (-221) (-63) 4096) (.box (-221) (-61) 4096)) (.box (-111) (-29) 2048) (.box (-109) (-31) 2048) (.box (-109) (-29) 2048)) (.box (-55) (-13) 1024) (.split (.split (.box (-215) (-63) 4096) (.box (-215) (-61) 4096) (.box (-213) (-63) 4096) (.box (-213) (-61) 4096)) (.split (.box (-215) (-59) 4096) (.box (-215) (-57) 4096) (.box (-213) (-59) 4096) (.box (-213) (-57) 4096)) (.split (.box (-211) (-63) 4096) (.box (-211) (-61) 4096) (.box (-209) (-63) 4096) (.split (.box (-419) (-123) 8192) (.box (-419) (-121) 8192) (.box (-417) (-123) 8192) (.box (-417) (-121) 8192))) (.split (.box (-211) (-59) 4096) (.box (-211) (-57) 4096) (.split (.box (-419) (-119) 8192) (.box (-419) (-117) 8192) (.box (-417) (-119) 8192) (.box (-417) (-117) 8192)) (.box (-209) (-57) 4096))) (.box (-53) (-13) 1024)),by decide +kernel⟩

private theorem cover13p50 : Certified face13.2 face13.1 (-27) (-5) 512 :=
  ⟨(.box (-27) (-5) 512),by decide +kernel⟩

private theorem cover13p53 : Certified face13.2 face13.1 (-103) (-31) 2048 :=
  ⟨(.split (.box (-207) (-63) 4096) (.split (.box (-415) (-123) 8192) (.box (-415) (-121) 8192) (.box (-413) (-123) 8192) (.box (-413) (-121) 8192)) (.box (-205) (-63) 4096) (.split (.box (-411) (-123) 8192) (.split (.box (-823) (-243) 16384) (.box (-823) (-241) 16384) (.box (-821) (-243) 16384) (.box (-821) (-241) 16384)) (.box (-409) (-123) 8192) (.split (.box (-819) (-243) 16384) (.box (-819) (-241) 16384) (.box (-817) (-243) 16384) (.box (-817) (-241) 16384)))),by decide +kernel⟩

private theorem cover13p54 : Certified face13.2 face13.1 (-103) (-29) 2048 :=
  ⟨(.split (.split (.box (-415) (-119) 8192) (.box (-415) (-117) 8192) (.box (-413) (-119) 8192) (.box (-413) (-117) 8192)) (.box (-207) (-57) 4096) (.split (.split (.box (-823) (-239) 16384) (.box (-823) (-237) 16384) (.box (-821) (-239) 16384) (.box (-821) (-237) 16384)) (.box (-411) (-117) 8192) (.split (.box (-819) (-239) 16384) (.box (-819) (-237) 16384) (.box (-817) (-239) 16384) (.box (-817) (-237) 16384)) (.box (-409) (-117) 8192)) (.box (-205) (-57) 4096)),by decide +kernel⟩

private theorem cover13p55 : Certified face13.2 face13.1 (-101) (-31) 2048 :=
  ⟨(.split (.box (-203) (-63) 4096) (.split (.box (-407) (-123) 8192) (.split (.box (-815) (-243) 16384) (.box (-815) (-241) 16384) (.box (-813) (-243) 16384) (.box (-813) (-241) 16384)) (.box (-405) (-123) 8192) (.box (-405) (-121) 8192)) (.box (-201) (-63) 4096) (.split (.box (-403) (-123) 8192) (.box (-403) (-121) 8192) (.box (-401) (-123) 8192) (.box (-401) (-121) 8192))),by decide +kernel⟩

private theorem cover13p57 : Certified face13.2 face13.1 (-203) (-59) 4096 :=
  ⟨(.split (.split (.box (-815) (-239) 16384) (.box (-815) (-237) 16384) (.box (-813) (-239) 16384) (.box (-813) (-237) 16384)) (.box (-407) (-117) 8192) (.split (.box (-811) (-239) 16384) (.box (-811) (-237) 16384) (.box (-809) (-239) 16384) (.box (-809) (-237) 16384)) (.split (.box (-811) (-235) 16384) (.box (-811) (-233) 16384) (.box (-809) (-235) 16384) (.box (-809) (-233) 16384))),by decide +kernel⟩

private theorem cover13p58 : Certified face13.2 face13.1 (-203) (-57) 4096 :=
  ⟨(.box (-203) (-57) 4096),by decide +kernel⟩

private theorem cover13p60 : Certified face13.2 face13.1 (-403) (-119) 8192 :=
  ⟨(.split (.box (-807) (-239) 16384) (.box (-807) (-237) 16384) (.box (-805) (-239) 16384) (.split (.box (-1611) (-475) 32768) (.box (-1611) (-473) 32768) (.box (-1609) (-475) 32768) (.box (-1609) (-473) 32768))),by decide +kernel⟩

private theorem cover13p61 : Certified face13.2 face13.1 (-403) (-117) 8192 :=
  ⟨(.split (.box (-807) (-235) 16384) (.box (-807) (-233) 16384) (.split (.box (-1611) (-471) 32768) (.box (-1611) (-469) 32768) (.box (-1609) (-471) 32768) (.box (-1609) (-469) 32768)) (.box (-805) (-233) 16384)),by decide +kernel⟩

private theorem cover13p62 : Certified face13.2 face13.1 (-401) (-119) 8192 :=
  ⟨(.split (.box (-803) (-239) 16384) (.split (.box (-1607) (-475) 32768) (.box (-1607) (-473) 32768) (.box (-1605) (-475) 32768) (.split (.box (-3211) (-947) 65536) (.box (-3211) (-945) 65536) (.box (-3209) (-947) 65536) (.box (-3209) (-945) 65536))) (.box (-801) (-239) 16384) (.split (.box (-1603) (-475) 32768) (.split (.box (-3207) (-947) 65536) (.box (-3207) (-945) 65536) (.box (-3205) (-947) 65536) (.box (-3205) (-945) 65536)) (.box (-1601) (-475) 32768) (.split (.box (-3203) (-947) 65536) (.box (-3203) (-945) 65536) (.box (-3201) (-947) 65536) (.box (-3201) (-945) 65536)))),by decide +kernel⟩

private theorem cover13p63 : Certified face13.2 face13.1 (-401) (-117) 8192 :=
  ⟨(.split (.split (.box (-1607) (-471) 32768) (.box (-1607) (-469) 32768) (.split (.box (-3211) (-943) 65536) (.box (-3211) (-941) 65536) (.box (-3209) (-943) 65536) (.box (-3209) (-941) 65536)) (.box (-1605) (-469) 32768)) (.box (-803) (-233) 16384) (.split (.split (.box (-3207) (-943) 65536) (.box (-3207) (-941) 65536) (.box (-3205) (-943) 65536) (.box (-3205) (-941) 65536)) (.box (-1603) (-469) 32768) (.split (.box (-3203) (-943) 65536) (.box (-3203) (-941) 65536) (.box (-3201) (-943) 65536) (.box (-3201) (-941) 65536)) (.box (-1601) (-469) 32768)) (.box (-801) (-233) 16384)),by decide +kernel⟩

private theorem cover13d59 : Certified face13.2 face13.1 (-201) (-59) 4096 :=
  merge (-201) (-59) 4096 cover13p60 cover13p61 cover13p62 cover13p63

private theorem cover13p64 : Certified face13.2 face13.1 (-201) (-57) 4096 :=
  ⟨(.split (.box (-403) (-115) 8192) (.box (-403) (-113) 8192) (.box (-401) (-115) 8192) (.box (-401) (-113) 8192)),by decide +kernel⟩

private theorem cover13d56 : Certified face13.2 face13.1 (-101) (-29) 2048 :=
  merge (-101) (-29) 2048 cover13p57 cover13p58 cover13d59 cover13p64

private theorem cover13d52 : Certified face13.2 face13.1 (-51) (-15) 1024 :=
  merge (-51) (-15) 1024 cover13p53 cover13p54 cover13p55 cover13d56

private theorem cover13p65 : Certified face13.2 face13.1 (-51) (-13) 1024 :=
  ⟨(.split (.box (-103) (-27) 2048) (.box (-103) (-25) 2048) (.box (-101) (-27) 2048) (.box (-101) (-25) 2048)),by decide +kernel⟩

private theorem cover13p67 : Certified face13.2 face13.1 (-99) (-31) 2048 :=
  ⟨(.split (.box (-199) (-63) 4096) (.box (-199) (-61) 4096) (.box (-197) (-63) 4096) (.box (-197) (-61) 4096)),by decide +kernel⟩

private theorem cover13p70 : Certified face13.2 face13.1 (-399) (-119) 8192 :=
  ⟨(.split (.box (-799) (-239) 16384) (.split (.box (-1599) (-475) 32768) (.split (.box (-3199) (-947) 65536) (.box (-3199) (-945) 65536) (.box (-3197) (-947) 65536) (.box (-3197) (-945) 65536)) (.box (-1597) (-475) 32768) (.box (-1597) (-473) 32768)) (.box (-797) (-239) 16384) (.split (.box (-1595) (-475) 32768) (.box (-1595) (-473) 32768) (.box (-1593) (-475) 32768) (.box (-1593) (-473) 32768))),by decide +kernel⟩

private theorem cover13p73 : Certified face13.2 face13.1 (-1599) (-471) 32768 :=
  ⟨(.split (.split (.box (-6399) (-1887) 131072) (.box (-6399) (-1885) 131072) (.box (-6397) (-1887) 131072) (.box (-6397) (-1885) 131072)) (.split (.box (-6399) (-1883) 131072) (.box (-6399) (-1881) 131072) (.box (-6397) (-1883) 131072) (.box (-6397) (-1881) 131072)) (.split (.box (-6395) (-1887) 131072) (.box (-6395) (-1885) 131072) (.box (-6393) (-1887) 131072) (.box (-6393) (-1885) 131072)) (.split (.box (-6395) (-1883) 131072) (.box (-6395) (-1881) 131072) (.box (-6393) (-1883) 131072) (.box (-6393) (-1881) 131072))),by decide +kernel⟩

private theorem cover13p74 : Certified face13.2 face13.1 (-1599) (-469) 32768 :=
  ⟨(.split (.box (-3199) (-939) 65536) (.box (-3199) (-937) 65536) (.box (-3197) (-939) 65536) (.box (-3197) (-937) 65536)),by decide +kernel⟩

private theorem cover13p75 : Certified face13.2 face13.1 (-1597) (-471) 32768 :=
  ⟨(.split (.split (.box (-6391) (-1887) 131072) (.box (-6391) (-1885) 131072) (.box (-6389) (-1887) 131072) (.box (-6389) (-1885) 131072)) (.split (.box (-6391) (-1883) 131072) (.box (-6391) (-1881) 131072) (.box (-6389) (-1883) 131072) (.box (-6389) (-1881) 131072)) (.box (-3193) (-943) 65536) (.split (.box (-6387) (-1883) 131072) (.box (-6387) (-1881) 131072) (.box (-6385) (-1883) 131072) (.box (-6385) (-1881) 131072))),by decide +kernel⟩

private theorem cover13p76 : Certified face13.2 face13.1 (-1597) (-469) 32768 :=
  ⟨(.split (.box (-3195) (-939) 65536) (.box (-3195) (-937) 65536) (.split (.box (-6387) (-1879) 131072) (.box (-6387) (-1877) 131072) (.box (-6385) (-1879) 131072) (.box (-6385) (-1877) 131072)) (.box (-3193) (-937) 65536)),by decide +kernel⟩

private theorem cover13d72 : Certified face13.2 face13.1 (-799) (-235) 16384 :=
  merge (-799) (-235) 16384 cover13p73 cover13p74 cover13p75 cover13p76

private theorem cover13p77 : Certified face13.2 face13.1 (-799) (-233) 16384 :=
  ⟨(.box (-799) (-233) 16384),by decide +kernel⟩

private theorem cover13p79 : Certified face13.2 face13.1 (-1595) (-471) 32768 :=
  ⟨(.split (.box (-3191) (-943) 65536) (.split (.box (-6383) (-1883) 131072) (.box (-6383) (-1881) 131072) (.box (-6381) (-1883) 131072) (.box (-6381) (-1881) 131072)) (.box (-3189) (-943) 65536) (.split (.box (-6379) (-1883) 131072) (.split (.box (-12759) (-3763) 262144) (.box (-12759) (-3761) 262144) (.box (-12757) (-3763) 262144) (.box (-12757) (-3761) 262144)) (.box (-6377) (-1883) 131072) (.split (.box (-12755) (-3763) 262144) (.box (-12755) (-3761) 262144) (.box (-12753) (-3763) 262144) (.box (-12753) (-3761) 262144)))),by decide +kernel⟩

private theorem cover13p80 : Certified face13.2 face13.1 (-1595) (-469) 32768 :=
  ⟨(.split (.split (.box (-6383) (-1879) 131072) (.box (-6383) (-1877) 131072) (.box (-6381) (-1879) 131072) (.box (-6381) (-1877) 131072)) (.box (-3191) (-937) 65536) (.split (.split (.box (-12759) (-3759) 262144) (.box (-12759) (-3757) 262144) (.box (-12757) (-3759) 262144) (.box (-12757) (-3757) 262144)) (.box (-6379) (-1877) 131072) (.split (.box (-12755) (-3759) 262144) (.box (-12755) (-3757) 262144) (.box (-12753) (-3759) 262144) (.box (-12753) (-3757) 262144)) (.box (-6377) (-1877) 131072)) (.box (-3189) (-937) 65536)),by decide +kernel⟩

private theorem cover13p81 : Certified face13.2 face13.1 (-1593) (-471) 32768 :=
  ⟨(.split (.box (-3187) (-943) 65536) (.split (.box (-6375) (-1883) 131072) (.split (.box (-12751) (-3763) 262144) (.box (-12751) (-3761) 262144) (.box (-12749) (-3763) 262144) (.box (-12749) (-3761) 262144)) (.box (-6373) (-1883) 131072) (.split (.box (-12747) (-3763) 262144) (.box (-12747) (-3761) 262144) (.box (-12745) (-3763) 262144) (.box (-12745) (-3761) 262144))) (.box (-3185) (-943) 65536) (.split (.box (-6371) (-1883) 131072) (.box (-6371) (-1881) 131072) (.box (-6369) (-1883) 131072) (.box (-6369) (-1881) 131072))),by decide +kernel⟩

private theorem cover13p82 : Certified face13.2 face13.1 (-1593) (-469) 32768 :=
  ⟨(.split (.split (.split (.box (-12751) (-3759) 262144) (.box (-12751) (-3757) 262144) (.box (-12749) (-3759) 262144) (.box (-12749) (-3757) 262144)) (.box (-6375) (-1877) 131072) (.split (.box (-12747) (-3759) 262144) (.box (-12747) (-3757) 262144) (.box (-12745) (-3759) 262144) (.box (-12745) (-3757) 262144)) (.box (-6373) (-1877) 131072)) (.box (-3187) (-937) 65536) (.split (.box (-6371) (-1879) 131072) (.box (-6371) (-1877) 131072) (.box (-6369) (-1879) 131072) (.box (-6369) (-1877) 131072)) (.box (-3185) (-937) 65536)),by decide +kernel⟩

private theorem cover13d78 : Certified face13.2 face13.1 (-797) (-235) 16384 :=
  merge (-797) (-235) 16384 cover13p79 cover13p80 cover13p81 cover13p82

private theorem cover13p83 : Certified face13.2 face13.1 (-797) (-233) 16384 :=
  ⟨(.split (.box (-1595) (-467) 32768) (.box (-1595) (-465) 32768) (.box (-1593) (-467) 32768) (.box (-1593) (-465) 32768)),by decide +kernel⟩

private theorem cover13d71 : Certified face13.2 face13.1 (-399) (-117) 8192 :=
  merge (-399) (-117) 8192 cover13d72 cover13p77 cover13d78 cover13p83

private theorem cover13p84 : Certified face13.2 face13.1 (-397) (-119) 8192 :=
  ⟨(.split (.box (-795) (-239) 16384) (.box (-795) (-237) 16384) (.box (-793) (-239) 16384) (.box (-793) (-237) 16384)),by decide +kernel⟩

private theorem cover13p87 : Certified face13.2 face13.1 (-1591) (-471) 32768 :=
  ⟨(.split (.box (-3183) (-943) 65536) (.split (.box (-6367) (-1883) 131072) (.box (-6367) (-1881) 131072) (.box (-6365) (-1883) 131072) (.box (-6365) (-1881) 131072)) (.box (-3181) (-943) 65536) (.box (-3181) (-941) 65536)),by decide +kernel⟩

private theorem cover13p88 : Certified face13.2 face13.1 (-1591) (-469) 32768 :=
  ⟨(.split (.split (.box (-6367) (-1879) 131072) (.box (-6367) (-1877) 131072) (.box (-6365) (-1879) 131072) (.box (-6365) (-1877) 131072)) (.box (-3183) (-937) 65536) (.split (.box (-6363) (-1879) 131072) (.box (-6363) (-1877) 131072) (.box (-6361) (-1879) 131072) (.box (-6361) (-1877) 131072)) (.split (.box (-6363) (-1875) 131072) (.box (-6363) (-1873) 131072) (.box (-6361) (-1875) 131072) (.box (-6361) (-1873) 131072))),by decide +kernel⟩

private theorem cover13p89 : Certified face13.2 face13.1 (-1589) (-471) 32768 :=
  ⟨(.split (.box (-3179) (-943) 65536) (.box (-3179) (-941) 65536) (.box (-3177) (-943) 65536) (.box (-3177) (-941) 65536)),by decide +kernel⟩

private theorem cover13p90 : Certified face13.2 face13.1 (-1589) (-469) 32768 :=
  ⟨(.split (.split (.box (-6359) (-1879) 131072) (.box (-6359) (-1877) 131072) (.box (-6357) (-1879) 131072) (.box (-6357) (-1877) 131072)) (.split (.box (-6359) (-1875) 131072) (.box (-6359) (-1873) 131072) (.box (-6357) (-1875) 131072) (.box (-6357) (-1873) 131072)) (.split (.box (-6355) (-1879) 131072) (.box (-6355) (-1877) 131072) (.box (-6353) (-1879) 131072) (.box (-6353) (-1877) 131072)) (.split (.box (-6355) (-1875) 131072) (.box (-6355) (-1873) 131072) (.box (-6353) (-1875) 131072) (.box (-6353) (-1873) 131072))),by decide +kernel⟩

private theorem cover13d86 : Certified face13.2 face13.1 (-795) (-235) 16384 :=
  merge (-795) (-235) 16384 cover13p87 cover13p88 cover13p89 cover13p90

private theorem cover13p91 : Certified face13.2 face13.1 (-795) (-233) 16384 :=
  ⟨(.split (.box (-1591) (-467) 32768) (.box (-1591) (-465) 32768) (.split (.box (-3179) (-935) 65536) (.box (-3179) (-933) 65536) (.box (-3177) (-935) 65536) (.box (-3177) (-933) 65536)) (.box (-1589) (-465) 32768)),by decide +kernel⟩

private theorem cover13p92 : Certified face13.2 face13.1 (-793) (-235) 16384 :=
  ⟨(.split (.box (-1587) (-471) 32768) (.split (.box (-3175) (-939) 65536) (.box (-3175) (-937) 65536) (.box (-3173) (-939) 65536) (.box (-3173) (-937) 65536)) (.box (-1585) (-471) 32768) (.split (.box (-3171) (-939) 65536) (.box (-3171) (-937) 65536) (.box (-3169) (-939) 65536) (.box (-3169) (-937) 65536))),by decide +kernel⟩

private theorem cover13p93 : Certified face13.2 face13.1 (-793) (-233) 16384 :=
  ⟨(.split (.split (.box (-3175) (-935) 65536) (.box (-3175) (-933) 65536) (.box (-3173) (-935) 65536) (.box (-3173) (-933) 65536)) (.box (-1587) (-465) 32768) (.split (.box (-3171) (-935) 65536) (.box (-3171) (-933) 65536) (.box (-3169) (-935) 65536) (.box (-3169) (-933) 65536)) (.box (-1585) (-465) 32768)),by decide +kernel⟩

private theorem cover13d85 : Certified face13.2 face13.1 (-397) (-117) 8192 :=
  merge (-397) (-117) 8192 cover13d86 cover13p91 cover13p92 cover13p93

private theorem cover13d69 : Certified face13.2 face13.1 (-199) (-59) 4096 :=
  merge (-199) (-59) 4096 cover13p70 cover13d71 cover13p84 cover13d85

private theorem cover13p94 : Certified face13.2 face13.1 (-199) (-57) 4096 :=
  ⟨(.split (.box (-399) (-115) 8192) (.box (-399) (-113) 8192) (.box (-397) (-115) 8192) (.box (-397) (-113) 8192)),by decide +kernel⟩

private theorem cover13p95 : Certified face13.2 face13.1 (-197) (-59) 4096 :=
  ⟨(.split (.split (.box (-791) (-239) 16384) (.box (-791) (-237) 16384) (.box (-789) (-239) 16384) (.box (-789) (-237) 16384)) (.split (.split (.box (-1583) (-471) 32768) (.split (.box (-3167) (-939) 65536) (.box (-3167) (-937) 65536) (.box (-3165) (-939) 65536) (.box (-3165) (-937) 65536)) (.box (-1581) (-471) 32768) (.box (-1581) (-469) 32768)) (.split (.split (.box (-3167) (-935) 65536) (.box (-3167) (-933) 65536) (.box (-3165) (-935) 65536) (.box (-3165) (-933) 65536)) (.box (-1583) (-465) 32768) (.box (-1581) (-467) 32768) (.box (-1581) (-465) 32768)) (.split (.box (-1579) (-471) 32768) (.box (-1579) (-469) 32768) (.box (-1577) (-471) 32768) (.box (-1577) (-469) 32768)) (.split (.box (-1579) (-467) 32768) (.box (-1579) (-465) 32768) (.box (-1577) (-467) 32768) (.box (-1577) (-465) 32768))) (.box (-393) (-119) 8192) (.split (.box (-787) (-235) 16384) (.box (-787) (-233) 16384) (.box (-785) (-235) 16384) (.box (-785) (-233) 16384))),by decide +kernel⟩

private theorem cover13p96 : Certified face13.2 face13.1 (-197) (-57) 4096 :=
  ⟨(.split (.split (.box (-791) (-231) 16384) (.box (-791) (-229) 16384) (.box (-789) (-231) 16384) (.box (-789) (-229) 16384)) (.box (-395) (-113) 8192) (.split (.box (-787) (-231) 16384) (.box (-787) (-229) 16384) (.box (-785) (-231) 16384) (.box (-785) (-229) 16384)) (.box (-393) (-113) 8192)),by decide +kernel⟩

private theorem cover13d68 : Certified face13.2 face13.1 (-99) (-29) 2048 :=
  merge (-99) (-29) 2048 cover13d69 cover13p94 cover13p95 cover13p96

private theorem cover13p97 : Certified face13.2 face13.1 (-97) (-31) 2048 :=
  ⟨(.split (.box (-195) (-63) 4096) (.box (-195) (-61) 4096) (.box (-193) (-63) 4096) (.box (-193) (-61) 4096)),by decide +kernel⟩

private theorem cover13p98 : Certified face13.2 face13.1 (-97) (-29) 2048 :=
  ⟨(.split (.split (.box (-391) (-119) 8192) (.split (.box (-783) (-235) 16384) (.box (-783) (-233) 16384) (.box (-781) (-235) 16384) (.box (-781) (-233) 16384)) (.box (-389) (-119) 8192) (.split (.box (-779) (-235) 16384) (.box (-779) (-233) 16384) (.box (-777) (-235) 16384) (.box (-777) (-233) 16384))) (.split (.split (.box (-783) (-231) 16384) (.box (-783) (-229) 16384) (.box (-781) (-231) 16384) (.box (-781) (-229) 16384)) (.box (-391) (-113) 8192) (.split (.box (-779) (-231) 16384) (.box (-779) (-229) 16384) (.box (-777) (-231) 16384) (.box (-777) (-229) 16384)) (.box (-389) (-113) 8192)) (.split (.box (-387) (-119) 8192) (.split (.box (-775) (-235) 16384) (.box (-775) (-233) 16384) (.box (-773) (-235) 16384) (.box (-773) (-233) 16384)) (.box (-385) (-119) 8192) (.box (-385) (-117) 8192)) (.split (.box (-387) (-115) 8192) (.box (-387) (-113) 8192) (.box (-385) (-115) 8192) (.box (-385) (-113) 8192))),by decide +kernel⟩

private theorem cover13d66 : Certified face13.2 face13.1 (-49) (-15) 1024 :=
  merge (-49) (-15) 1024 cover13p67 cover13d68 cover13p97 cover13p98

private theorem cover13p99 : Certified face13.2 face13.1 (-49) (-13) 1024 :=
  ⟨(.split (.box (-99) (-27) 2048) (.box (-99) (-25) 2048) (.split (.box (-195) (-55) 4096) (.box (-195) (-53) 4096) (.box (-193) (-55) 4096) (.box (-193) (-53) 4096)) (.box (-97) (-25) 2048)),by decide +kernel⟩

private theorem cover13d51 : Certified face13.2 face13.1 (-25) (-7) 512 :=
  merge (-25) (-7) 512 cover13d52 cover13p65 cover13d66 cover13p99

private theorem cover13p100 : Certified face13.2 face13.1 (-25) (-5) 512 :=
  ⟨(.box (-25) (-5) 512),by decide +kernel⟩

private theorem cover13d48 : Certified face13.2 face13.1 (-13) (-3) 256 :=
  merge (-13) (-3) 256 cover13p49 cover13p50 cover13d51 cover13p100

private theorem cover13p101 : Certified face13.2 face13.1 (-13) (-1) 256 :=
  ⟨(.box (-13) (-1) 256),by decide +kernel⟩

private theorem cover13d45 : Certified face13.2 face13.1 (-7) (-1) 128 :=
  merge (-7) (-1) 128 cover13p46 cover13p47 cover13d48 cover13p101

private theorem cover13p102 : Certified face13.2 face13.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.split (.box (-47) (-19) 1024) (.box (-47) (-17) 1024) (.box (-45) (-19) 1024) (.box (-45) (-17) 1024)) (.box (-21) (-11) 512) (.split (.box (-43) (-19) 1024) (.box (-43) (-17) 1024) (.box (-41) (-19) 1024) (.box (-41) (-17) 1024))) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.split (.box (-39) (-19) 1024) (.box (-39) (-17) 1024) (.box (-37) (-19) 1024) (.box (-37) (-17) 1024)) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover13p106 : Certified face13.2 face13.1 (-47) (-15) 1024 :=
  ⟨(.split (.box (-95) (-31) 2048) (.split (.split (.box (-383) (-119) 8192) (.box (-383) (-117) 8192) (.box (-381) (-119) 8192) (.box (-381) (-117) 8192)) (.split (.box (-383) (-115) 8192) (.box (-383) (-113) 8192) (.box (-381) (-115) 8192) (.box (-381) (-113) 8192)) (.box (-189) (-59) 4096) (.split (.box (-379) (-115) 8192) (.box (-379) (-113) 8192) (.box (-377) (-115) 8192) (.box (-377) (-113) 8192))) (.box (-93) (-31) 2048) (.split (.box (-187) (-59) 4096) (.split (.box (-375) (-115) 8192) (.box (-375) (-113) 8192) (.box (-373) (-115) 8192) (.box (-373) (-113) 8192)) (.box (-185) (-59) 4096) (.split (.box (-371) (-115) 8192) (.box (-371) (-113) 8192) (.box (-369) (-115) 8192) (.box (-369) (-113) 8192)))),by decide +kernel⟩

private theorem cover13p107 : Certified face13.2 face13.1 (-47) (-13) 1024 :=
  ⟨(.split (.split (.box (-191) (-55) 4096) (.box (-191) (-53) 4096) (.box (-189) (-55) 4096) (.box (-189) (-53) 4096)) (.box (-95) (-25) 2048) (.split (.box (-187) (-55) 4096) (.box (-187) (-53) 4096) (.box (-185) (-55) 4096) (.box (-185) (-53) 4096)) (.box (-93) (-25) 2048)),by decide +kernel⟩

private theorem cover13p108 : Certified face13.2 face13.1 (-45) (-15) 1024 :=
  ⟨(.split (.box (-91) (-31) 2048) (.split (.box (-183) (-59) 4096) (.box (-183) (-57) 4096) (.box (-181) (-59) 4096) (.box (-181) (-57) 4096)) (.box (-89) (-31) 2048) (.split (.box (-179) (-59) 4096) (.box (-179) (-57) 4096) (.box (-177) (-59) 4096) (.box (-177) (-57) 4096))),by decide +kernel⟩

private theorem cover13p109 : Certified face13.2 face13.1 (-45) (-13) 1024 :=
  ⟨(.split (.split (.box (-183) (-55) 4096) (.box (-183) (-53) 4096) (.box (-181) (-55) 4096) (.box (-181) (-53) 4096)) (.box (-91) (-25) 2048) (.split (.box (-179) (-55) 4096) (.box (-179) (-53) 4096) (.box (-177) (-55) 4096) (.box (-177) (-53) 4096)) (.box (-89) (-25) 2048)),by decide +kernel⟩

private theorem cover13d105 : Certified face13.2 face13.1 (-23) (-7) 512 :=
  merge (-23) (-7) 512 cover13p106 cover13p107 cover13p108 cover13p109

private theorem cover13p110 : Certified face13.2 face13.1 (-23) (-5) 512 :=
  ⟨(.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)),by decide +kernel⟩

private theorem cover13p111 : Certified face13.2 face13.1 (-21) (-7) 512 :=
  ⟨(.split (.split (.box (-87) (-31) 2048) (.box (-87) (-29) 2048) (.box (-85) (-31) 2048) (.box (-85) (-29) 2048)) (.split (.box (-87) (-27) 2048) (.box (-87) (-25) 2048) (.box (-85) (-27) 2048) (.box (-85) (-25) 2048)) (.split (.box (-83) (-31) 2048) (.box (-83) (-29) 2048) (.box (-81) (-31) 2048) (.box (-81) (-29) 2048)) (.split (.box (-83) (-27) 2048) (.box (-83) (-25) 2048) (.box (-81) (-27) 2048) (.box (-81) (-25) 2048))),by decide +kernel⟩

private theorem cover13p112 : Certified face13.2 face13.1 (-21) (-5) 512 :=
  ⟨(.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.box (-41) (-11) 1024) (.box (-41) (-9) 1024)),by decide +kernel⟩

private theorem cover13d104 : Certified face13.2 face13.1 (-11) (-3) 256 :=
  merge (-11) (-3) 256 cover13d105 cover13p110 cover13p111 cover13p112

private theorem cover13p113 : Certified face13.2 face13.1 (-11) (-1) 256 :=
  ⟨(.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)),by decide +kernel⟩

private theorem cover13p115 : Certified face13.2 face13.1 (-19) (-7) 512 :=
  ⟨(.split (.box (-39) (-15) 1024) (.split (.box (-79) (-27) 2048) (.box (-79) (-25) 2048) (.box (-77) (-27) 2048) (.box (-77) (-25) 2048)) (.box (-37) (-15) 1024) (.split (.box (-75) (-27) 2048) (.box (-75) (-25) 2048) (.box (-73) (-27) 2048) (.box (-73) (-25) 2048))),by decide +kernel⟩

private theorem cover13p116 : Certified face13.2 face13.1 (-19) (-5) 512 :=
  ⟨(.split (.split (.box (-79) (-23) 2048) (.box (-79) (-21) 2048) (.box (-77) (-23) 2048) (.box (-77) (-21) 2048)) (.box (-39) (-9) 1024) (.split (.box (-75) (-23) 2048) (.box (-75) (-21) 2048) (.box (-73) (-23) 2048) (.box (-73) (-21) 2048)) (.box (-37) (-9) 1024)),by decide +kernel⟩

private theorem cover13p117 : Certified face13.2 face13.1 (-17) (-7) 512 :=
  ⟨(.split (.box (-35) (-15) 1024) (.split (.box (-71) (-27) 2048) (.box (-71) (-25) 2048) (.box (-69) (-27) 2048) (.box (-69) (-25) 2048)) (.box (-33) (-15) 1024) (.split (.box (-67) (-27) 2048) (.box (-67) (-25) 2048) (.box (-65) (-27) 2048) (.box (-65) (-25) 2048))),by decide +kernel⟩

private theorem cover13p118 : Certified face13.2 face13.1 (-17) (-5) 512 :=
  ⟨(.split (.split (.box (-71) (-23) 2048) (.box (-71) (-21) 2048) (.box (-69) (-23) 2048) (.box (-69) (-21) 2048)) (.box (-35) (-9) 1024) (.split (.box (-67) (-23) 2048) (.box (-67) (-21) 2048) (.box (-65) (-23) 2048) (.box (-65) (-21) 2048)) (.box (-33) (-9) 1024)),by decide +kernel⟩

private theorem cover13d114 : Certified face13.2 face13.1 (-9) (-3) 256 :=
  merge (-9) (-3) 256 cover13p115 cover13p116 cover13p117 cover13p118

private theorem cover13p119 : Certified face13.2 face13.1 (-9) (-1) 256 :=
  ⟨(.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover13d103 : Certified face13.2 face13.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover13d104 cover13p113 cover13d114 cover13p119

private theorem cover13d39 : Certified face13.2 face13.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover13d40 cover13d45 cover13p102 cover13d103

private theorem cover13p120 : Certified face13.2 face13.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover13p122 : Certified face13.2 face13.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover13p125 : Certified face13.2 face13.1 (-15) (-7) 512 :=
  ⟨(.split (.box (-31) (-15) 1024) (.split (.box (-63) (-27) 2048) (.box (-63) (-25) 2048) (.box (-61) (-27) 2048) (.box (-61) (-25) 2048)) (.box (-29) (-15) 1024) (.split (.box (-59) (-27) 2048) (.box (-59) (-25) 2048) (.box (-57) (-27) 2048) (.box (-57) (-25) 2048))),by decide +kernel⟩

private theorem cover13p126 : Certified face13.2 face13.1 (-15) (-5) 512 :=
  ⟨(.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.split (.box (-59) (-23) 2048) (.box (-59) (-21) 2048) (.box (-57) (-23) 2048) (.box (-57) (-21) 2048)) (.box (-29) (-9) 1024)),by decide +kernel⟩

private theorem cover13p127 : Certified face13.2 face13.1 (-13) (-7) 512 :=
  ⟨(.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)),by decide +kernel⟩

private theorem cover13p128 : Certified face13.2 face13.1 (-13) (-5) 512 :=
  ⟨(.split (.split (.box (-55) (-23) 2048) (.box (-55) (-21) 2048) (.box (-53) (-23) 2048) (.box (-53) (-21) 2048)) (.split (.box (-55) (-19) 2048) (.box (-55) (-17) 2048) (.box (-53) (-19) 2048) (.box (-53) (-17) 2048)) (.split (.box (-51) (-23) 2048) (.box (-51) (-21) 2048) (.box (-49) (-23) 2048) (.box (-49) (-21) 2048)) (.split (.box (-51) (-19) 2048) (.box (-51) (-17) 2048) (.box (-49) (-19) 2048) (.box (-49) (-17) 2048))),by decide +kernel⟩

private theorem cover13d124 : Certified face13.2 face13.1 (-7) (-3) 256 :=
  merge (-7) (-3) 256 cover13p125 cover13p126 cover13p127 cover13p128

private theorem cover13p129 : Certified face13.2 face13.1 (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.box (-25) (-7) 1024) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover13p131 : Certified face13.2 face13.1 (-11) (-7) 512 :=
  ⟨(.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)),by decide +kernel⟩

private theorem cover13p132 : Certified face13.2 face13.1 (-11) (-5) 512 :=
  ⟨(.split (.split (.box (-47) (-23) 2048) (.box (-47) (-21) 2048) (.box (-45) (-23) 2048) (.box (-45) (-21) 2048)) (.split (.box (-47) (-19) 2048) (.box (-47) (-17) 2048) (.box (-45) (-19) 2048) (.box (-45) (-17) 2048)) (.split (.box (-43) (-23) 2048) (.box (-43) (-21) 2048) (.box (-41) (-23) 2048) (.box (-41) (-21) 2048)) (.split (.split (.box (-87) (-39) 4096) (.box (-87) (-37) 4096) (.box (-85) (-39) 4096) (.box (-85) (-37) 4096)) (.box (-43) (-17) 2048) (.split (.box (-83) (-39) 4096) (.box (-83) (-37) 4096) (.box (-81) (-39) 4096) (.box (-81) (-37) 4096)) (.split (.box (-83) (-35) 4096) (.box (-83) (-33) 4096) (.box (-81) (-35) 4096) (.box (-81) (-33) 4096)))),by decide +kernel⟩

private theorem cover13p133 : Certified face13.2 face13.1 (-9) (-7) 512 :=
  ⟨(.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)),by decide +kernel⟩

private theorem cover13p134 : Certified face13.2 face13.1 (-9) (-5) 512 :=
  ⟨(.split (.split (.box (-39) (-23) 2048) (.box (-39) (-21) 2048) (.box (-37) (-23) 2048) (.box (-37) (-21) 2048)) (.split (.split (.box (-79) (-39) 4096) (.box (-79) (-37) 4096) (.box (-77) (-39) 4096) (.box (-77) (-37) 4096)) (.split (.box (-79) (-35) 4096) (.box (-79) (-33) 4096) (.box (-77) (-35) 4096) (.box (-77) (-33) 4096)) (.split (.box (-75) (-39) 4096) (.box (-75) (-37) 4096) (.box (-73) (-39) 4096) (.box (-73) (-37) 4096)) (.split (.box (-75) (-35) 4096) (.box (-75) (-33) 4096) (.box (-73) (-35) 4096) (.box (-73) (-33) 4096))) (.box (-17) (-11) 1024) (.split (.box (-35) (-19) 2048) (.split (.box (-71) (-35) 4096) (.box (-71) (-33) 4096) (.box (-69) (-35) 4096) (.box (-69) (-33) 4096)) (.box (-33) (-19) 2048) (.split (.box (-67) (-35) 4096) (.box (-67) (-33) 4096) (.box (-65) (-35) 4096) (.box (-65) (-33) 4096)))),by decide +kernel⟩

private theorem cover13d130 : Certified face13.2 face13.1 (-5) (-3) 256 :=
  merge (-5) (-3) 256 cover13p131 cover13p132 cover13p133 cover13p134

private theorem cover13p135 : Certified face13.2 face13.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.split (.box (-43) (-15) 2048) (.box (-43) (-13) 2048) (.box (-41) (-15) 2048) (.box (-41) (-13) 2048)) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.split (.box (-39) (-15) 2048) (.box (-39) (-13) 2048) (.split (.box (-75) (-31) 4096) (.box (-75) (-29) 4096) (.box (-73) (-31) 4096) (.box (-73) (-29) 4096)) (.box (-37) (-13) 2048)) (.box (-19) (-5) 1024) (.split (.split (.box (-71) (-31) 4096) (.box (-71) (-29) 4096) (.box (-69) (-31) 4096) (.box (-69) (-29) 4096)) (.box (-35) (-13) 2048) (.split (.box (-67) (-31) 4096) (.box (-67) (-29) 4096) (.box (-65) (-31) 4096) (.box (-65) (-29) 4096)) (.box (-33) (-13) 2048)) (.box (-17) (-5) 1024)) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem cover13d123 : Certified face13.2 face13.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover13d124 cover13p129 cover13d130 cover13p135

private theorem cover13p136 : Certified face13.2 face13.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover13p138 : Certified face13.2 face13.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.split (.box (-31) (-19) 2048) (.split (.box (-63) (-35) 4096) (.box (-63) (-33) 4096) (.box (-61) (-35) 4096) (.box (-61) (-33) 4096)) (.box (-29) (-19) 2048) (.box (-29) (-17) 2048)) (.box (-13) (-11) 1024) (.split (.box (-27) (-19) 2048) (.box (-27) (-17) 2048) (.box (-25) (-19) 2048) (.box (-25) (-17) 2048))) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover13p140 : Certified face13.2 face13.1 (-7) (-3) 512 :=
  ⟨(.split (.split (.split (.box (-63) (-31) 4096) (.box (-63) (-29) 4096) (.box (-61) (-31) 4096) (.box (-61) (-29) 4096)) (.box (-31) (-13) 2048) (.split (.box (-59) (-31) 4096) (.box (-59) (-29) 4096) (.box (-57) (-31) 4096) (.box (-57) (-29) 4096)) (.split (.box (-59) (-27) 4096) (.box (-59) (-25) 4096) (.box (-57) (-27) 4096) (.box (-57) (-25) 4096))) (.split (.box (-31) (-11) 2048) (.box (-31) (-9) 2048) (.box (-29) (-11) 2048) (.box (-29) (-9) 2048)) (.split (.split (.box (-55) (-31) 4096) (.box (-55) (-29) 4096) (.box (-53) (-31) 4096) (.box (-53) (-29) 4096)) (.box (-27) (-13) 2048) (.box (-25) (-15) 2048) (.box (-25) (-13) 2048)) (.split (.box (-27) (-11) 2048) (.box (-27) (-9) 2048) (.box (-25) (-11) 2048) (.box (-25) (-9) 2048))),by decide +kernel⟩

private theorem cover13p141 : Certified face13.2 face13.1 (-7) (-1) 512 :=
  ⟨(.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)),by decide +kernel⟩

private theorem cover13p142 : Certified face13.2 face13.1 (-5) (-3) 512 :=
  ⟨(.split (.split (.box (-23) (-15) 2048) (.box (-23) (-13) 2048) (.box (-21) (-15) 2048) (.box (-21) (-13) 2048)) (.split (.box (-23) (-11) 2048) (.box (-23) (-9) 2048) (.box (-21) (-11) 2048) (.box (-21) (-9) 2048)) (.box (-9) (-7) 1024) (.split (.box (-19) (-11) 2048) (.box (-19) (-9) 2048) (.box (-17) (-11) 2048) (.box (-17) (-9) 2048))),by decide +kernel⟩

private theorem cover13p143 : Certified face13.2 face13.1 (-5) (-1) 512 :=
  ⟨(.split (.split (.box (-23) (-7) 2048) (.box (-23) (-5) 2048) (.box (-21) (-7) 2048) (.box (-21) (-5) 2048)) (.box (-11) (-1) 1024) (.split (.box (-19) (-7) 2048) (.box (-19) (-5) 2048) (.box (-17) (-7) 2048) (.box (-17) (-5) 2048)) (.split (.box (-19) (-3) 2048) (.box (-19) (-1) 2048) (.box (-17) (-3) 2048) (.box (-17) (-1) 2048))),by decide +kernel⟩

private theorem cover13d139 : Certified face13.2 face13.1 (-3) (-1) 256 :=
  merge (-3) (-1) 256 cover13p140 cover13p141 cover13p142 cover13p143

private theorem cover13p144 : Certified face13.2 face13.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover13p146 : Certified face13.2 face13.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.split (.box (-15) (-11) 2048) (.box (-15) (-9) 2048) (.box (-13) (-11) 2048) (.box (-13) (-9) 2048)) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover13p148 : Certified face13.2 face13.1 (-7) (-3) 1024 :=
  ⟨(.split (.box (-15) (-7) 2048) (.split (.box (-31) (-11) 4096) (.box (-31) (-9) 4096) (.box (-29) (-11) 4096) (.box (-29) (-9) 4096)) (.split (.box (-27) (-15) 4096) (.box (-27) (-13) 4096) (.box (-25) (-15) 4096) (.box (-25) (-13) 4096)) (.split (.box (-27) (-11) 4096) (.box (-27) (-9) 4096) (.box (-25) (-11) 4096) (.box (-25) (-9) 4096))),by decide +kernel⟩

private theorem cover13p149 : Certified face13.2 face13.1 (-7) (-1) 1024 :=
  ⟨(.split (.box (-15) (-3) 2048) (.box (-15) (-1) 2048) (.split (.box (-27) (-7) 4096) (.box (-27) (-5) 4096) (.box (-25) (-7) 4096) (.box (-25) (-5) 4096)) (.box (-13) (-1) 2048)),by decide +kernel⟩

private theorem cover13p150 : Certified face13.2 face13.1 (-5) (-3) 1024 :=
  ⟨(.split (.box (-11) (-7) 2048) (.split (.box (-23) (-11) 4096) (.box (-23) (-9) 4096) (.box (-21) (-11) 4096) (.box (-21) (-9) 4096)) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.box (-19) (-9) 4096) (.box (-17) (-11) 4096) (.box (-17) (-9) 4096))),by decide +kernel⟩

private theorem cover13p151 : Certified face13.2 face13.1 (-5) (-1) 1024 :=
  ⟨(.split (.split (.box (-23) (-7) 4096) (.box (-23) (-5) 4096) (.box (-21) (-7) 4096) (.box (-21) (-5) 4096)) (.box (-11) (-1) 2048) (.split (.box (-19) (-7) 4096) (.box (-19) (-5) 4096) (.box (-17) (-7) 4096) (.box (-17) (-5) 4096)) (.box (-9) (-1) 2048)),by decide +kernel⟩

private theorem cover13d147 : Certified face13.2 face13.1 (-3) (-1) 512 :=
  merge (-3) (-1) 512 cover13p148 cover13p149 cover13p150 cover13p151

private theorem cover13p152 : Certified face13.2 face13.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover13p153 : Certified face13.2 face13.1 (-1) (-1) 512 :=
  ⟨(.split (.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.box (-5) (-5) 2048)) (.split (.split (.box (-15) (-7) 4096) (.box (-15) (-5) 4096) (.box (-13) (-7) 4096) (.box (-13) (-5) 4096)) (.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)) (.split (.box (-11) (-7) 4096) (.box (-11) (-5) 4096) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)) (.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.box (-9) (-3) 4096) (.box (-9) (-1) 4096))) (.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)) (.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048))),by decide +kernel⟩

private theorem cover13d145 : Certified face13.2 face13.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover13p146 cover13d147 cover13p152 cover13p153

private theorem cover13d137 : Certified face13.2 face13.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover13p138 cover13d139 cover13p144 cover13d145

private theorem cover13d121 : Certified face13.2 face13.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover13p122 cover13d123 cover13p136 cover13d137

private theorem cover13d37 : Certified face13.2 face13.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover13p38 cover13d39 cover13p120 cover13d121

private theorem cover13d21 : Certified face13.2 face13.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover13p22 cover13d23 cover13p36 cover13d37

private theorem cover13d9 : Certified face13.2 face13.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover13p10 cover13d11 cover13p20 cover13d21

private theorem cover13d5 : Certified face13.2 face13.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover13p6 cover13p7 cover13p8 cover13d9

private theorem cover13d1 : Certified face13.2 face13.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover13p2 cover13p3 cover13p4 cover13d5

private theorem cover13p155 : Certified face13.2 face13.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover13p156 : Certified face13.2 face13.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover13p158 : Certified face13.2 face13.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.box (-9) 1 32) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover13p159 : Certified face13.2 face13.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover13p161 : Certified face13.2 face13.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.split (.box (-27) 1 128) (.box (-27) 3 128) (.box (-25) 1 128) (.box (-25) 3 128)) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.split (.box (-35) 5 256) (.box (-35) 7 256) (.box (-33) 5 256) (.box (-33) 7 256))) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover13p162 : Certified face13.2 face13.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover13p165 : Certified face13.2 face13.1 (-7) 1 64 :=
  ⟨(.split (.box (-15) 1 128) (.split (.box (-31) 5 256) (.box (-31) 7 256) (.box (-29) 5 256) (.box (-29) 7 256)) (.box (-13) 1 128) (.split (.box (-27) 5 256) (.box (-27) 7 256) (.box (-25) 5 256) (.box (-25) 7 256))),by decide +kernel⟩

private theorem cover13p166 : Certified face13.2 face13.1 (-7) 3 64 :=
  ⟨(.box (-7) 3 64),by decide +kernel⟩

private theorem cover13p167 : Certified face13.2 face13.1 (-5) 1 64 :=
  ⟨(.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.split (.box (-43) 9 512) (.box (-43) 11 512) (.box (-41) 9 512) (.box (-41) 11 512)) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.split (.box (-39) 9 512) (.box (-39) 11 512) (.box (-37) 9 512) (.box (-37) 11 512)) (.split (.box (-39) 13 512) (.box (-39) 15 512) (.box (-37) 13 512) (.box (-37) 15 512)) (.box (-17) 5 256) (.split (.box (-35) 13 512) (.box (-35) 15 512) (.box (-33) 13 512) (.box (-33) 15 512)))),by decide +kernel⟩

private theorem cover13p168 : Certified face13.2 face13.1 (-5) 3 64 :=
  ⟨(.box (-5) 3 64),by decide +kernel⟩

private theorem cover13d164 : Certified face13.2 face13.1 (-3) 1 32 :=
  merge (-3) 1 32 cover13p165 cover13p166 cover13p167 cover13p168

private theorem cover13p169 : Certified face13.2 face13.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover13p171 : Certified face13.2 face13.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.split (.box (-31) 13 512) (.box (-31) 15 512) (.box (-29) 13 512) (.box (-29) 15 512)) (.box (-13) 5 256) (.split (.box (-27) 13 512) (.box (-27) 15 512) (.box (-25) 13 512) (.box (-25) 15 512))) (.split (.box (-11) 1 256) (.box (-11) 3 256) (.box (-9) 1 256) (.box (-9) 3 256)) (.split (.box (-11) 5 256) (.box (-11) 7 256) (.box (-9) 5 256) (.box (-9) 7 256))),by decide +kernel⟩

private theorem cover13p172 : Certified face13.2 face13.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover13p174 : Certified face13.2 face13.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.box (-7) 3 256) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512))),by decide +kernel⟩

private theorem cover13p175 : Certified face13.2 face13.1 (-3) 3 128 :=
  ⟨(.split (.box (-7) 5 256) (.box (-7) 7 256) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.box (-5) 7 256)),by decide +kernel⟩

private theorem cover13p177 : Certified face13.2 face13.1 (-3) 1 256 :=
  ⟨(.split (.split (.box (-15) 1 1024) (.box (-15) 3 1024) (.box (-13) 1 1024) (.box (-13) 3 1024)) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover13p178 : Certified face13.2 face13.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.split (.box (-11) 9 1024) (.box (-11) 11 1024) (.box (-9) 9 1024) (.box (-9) 11 1024)) (.split (.box (-11) 13 1024) (.box (-11) 15 1024) (.box (-9) 13 1024) (.box (-9) 15 1024))),by decide +kernel⟩

private theorem cover13p180 : Certified face13.2 face13.1 (-3) 1 512 :=
  ⟨(.split (.split (.box (-15) 1 2048) (.box (-15) 3 2048) (.box (-13) 1 2048) (.box (-13) 3 2048)) (.box (-7) 3 1024) (.split (.box (-11) 1 2048) (.box (-11) 3 2048) (.box (-9) 1 2048) (.box (-9) 3 2048)) (.split (.box (-11) 5 2048) (.box (-11) 7 2048) (.box (-9) 5 2048) (.box (-9) 7 2048))),by decide +kernel⟩

private theorem cover13p181 : Certified face13.2 face13.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.split (.box (-11) 9 2048) (.box (-11) 11 2048) (.box (-9) 9 2048) (.box (-9) 11 2048)) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover13p183 : Certified face13.2 face13.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.split (.box (-11) 5 4096) (.box (-11) 7 4096) (.box (-9) 5 4096) (.box (-9) 7 4096))),by decide +kernel⟩

private theorem cover13p184 : Certified face13.2 face13.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover13p185 : Certified face13.2 face13.1 (-1) 1 1024 :=
  ⟨(.split (.split (.box (-7) 1 4096) (.box (-7) 3 4096) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.box (-5) 5 4096) (.box (-5) 7 4096)) (.box (-1) 1 2048) (.split (.box (-3) 5 4096) (.box (-3) 7 4096) (.box (-1) 5 4096) (.box (-1) 7 4096))),by decide +kernel⟩

private theorem cover13p186 : Certified face13.2 face13.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.box (-3) 7 2048) (.split (.box (-3) 9 4096) (.box (-3) 11 4096) (.box (-1) 9 4096) (.box (-1) 11 4096)) (.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.box (-1) 13 4096) (.box (-1) 15 4096))),by decide +kernel⟩

private theorem cover13d182 : Certified face13.2 face13.1 (-1) 1 512 :=
  merge (-1) 1 512 cover13p183 cover13p184 cover13p185 cover13p186

private theorem cover13p187 : Certified face13.2 face13.1 (-1) 3 512 :=
  ⟨(.split (.split (.box (-7) 9 2048) (.box (-7) 11 2048) (.box (-5) 9 2048) (.box (-5) 11 2048)) (.split (.box (-7) 13 2048) (.box (-7) 15 2048) (.box (-5) 13 2048) (.box (-5) 15 2048)) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover13d179 : Certified face13.2 face13.1 (-1) 1 256 :=
  merge (-1) 1 256 cover13p180 cover13p181 cover13d182 cover13p187

private theorem cover13p188 : Certified face13.2 face13.1 (-1) 3 256 :=
  ⟨(.split (.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)) (.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.split (.box (-3) 21 2048) (.box (-3) 23 2048) (.box (-1) 21 2048) (.box (-1) 23 2048))) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover13d176 : Certified face13.2 face13.1 (-1) 1 128 :=
  merge (-1) 1 128 cover13p177 cover13p178 cover13d179 cover13p188

private theorem cover13p190 : Certified face13.2 face13.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover13p191 : Certified face13.2 face13.1 (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem cover13p192 : Certified face13.2 face13.1 (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover13p193 : Certified face13.2 face13.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.split (.box (-3) 49 2048) (.box (-3) 51 2048) (.box (-1) 49 2048) (.box (-1) 51 2048)) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover13d189 : Certified face13.2 face13.1 (-1) 3 128 :=
  merge (-1) 3 128 cover13p190 cover13p191 cover13p192 cover13p193

private theorem cover13d173 : Certified face13.2 face13.1 (-1) 1 64 :=
  merge (-1) 1 64 cover13p174 cover13p175 cover13d176 cover13d189

private theorem cover13p194 : Certified face13.2 face13.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover13d170 : Certified face13.2 face13.1 (-1) 1 32 :=
  merge (-1) 1 32 cover13p171 cover13p172 cover13d173 cover13p194

private theorem cover13p195 : Certified face13.2 face13.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover13d163 : Certified face13.2 face13.1 (-1) 1 16 :=
  merge (-1) 1 16 cover13d164 cover13p169 cover13d170 cover13p195

private theorem cover13p196 : Certified face13.2 face13.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover13d160 : Certified face13.2 face13.1 (-1) 1 8 :=
  merge (-1) 1 8 cover13p161 cover13p162 cover13d163 cover13p196

private theorem cover13p197 : Certified face13.2 face13.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover13d157 : Certified face13.2 face13.1 (-1) 1 4 :=
  merge (-1) 1 4 cover13p158 cover13p159 cover13d160 cover13p197

private theorem cover13p198 : Certified face13.2 face13.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover13d154 : Certified face13.2 face13.1 (-1) 1 2 :=
  merge (-1) 1 2 cover13p155 cover13p156 cover13d157 cover13p198

private theorem cover13p200 : Certified face13.2 face13.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover13p202 : Certified face13.2 face13.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover13p204 : Certified face13.2 face13.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover13p206 : Certified face13.2 face13.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover13p207 : Certified face13.2 face13.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover13p208 : Certified face13.2 face13.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover13p209 : Certified face13.2 face13.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover13d205 : Certified face13.2 face13.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover13p206 cover13p207 cover13p208 cover13p209

private theorem cover13p210 : Certified face13.2 face13.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover13p211 : Certified face13.2 face13.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover13d203 : Certified face13.2 face13.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover13p204 cover13d205 cover13p210 cover13p211

private theorem cover13p212 : Certified face13.2 face13.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover13p213 : Certified face13.2 face13.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover13d201 : Certified face13.2 face13.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover13p202 cover13d203 cover13p212 cover13p213

private theorem cover13p214 : Certified face13.2 face13.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover13p215 : Certified face13.2 face13.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover13d199 : Certified face13.2 face13.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover13p200 cover13d201 cover13p214 cover13p215

private theorem cover13p224 : Certified face13.2 face13.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.box 1 5 2048) (.split (.box 1 13 4096) (.box 1 15 4096) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover13p225 : Certified face13.2 face13.1 1 3 512 :=
  ⟨(.split (.split (.split (.box 1 17 4096) (.box 1 19 4096) (.box 3 17 4096) (.box 3 19 4096)) (.box 1 11 2048) (.box 3 9 2048) (.box 3 11 2048)) (.split (.box 1 13 2048) (.box 1 15 2048) (.box 3 13 2048) (.box 3 15 2048)) (.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)) (.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048))),by decide +kernel⟩

private theorem cover13p226 : Certified face13.2 face13.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover13p227 : Certified face13.2 face13.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover13d223 : Certified face13.2 face13.1 1 1 256 :=
  merge 1 1 256 cover13p224 cover13p225 cover13p226 cover13p227

private theorem cover13p229 : Certified face13.2 face13.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)) (.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover13p230 : Certified face13.2 face13.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover13p231 : Certified face13.2 face13.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover13p232 : Certified face13.2 face13.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover13d228 : Certified face13.2 face13.1 1 3 256 :=
  merge 1 3 256 cover13p229 cover13p230 cover13p231 cover13p232

private theorem cover13p233 : Certified face13.2 face13.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover13p234 : Certified face13.2 face13.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover13d222 : Certified face13.2 face13.1 1 1 128 :=
  merge 1 1 128 cover13d223 cover13d228 cover13p233 cover13p234

private theorem cover13p237 : Certified face13.2 face13.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover13p238 : Certified face13.2 face13.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover13p239 : Certified face13.2 face13.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover13p240 : Certified face13.2 face13.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover13d236 : Certified face13.2 face13.1 1 5 256 :=
  merge 1 5 256 cover13p237 cover13p238 cover13p239 cover13p240

private theorem cover13p242 : Certified face13.2 face13.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover13p243 : Certified face13.2 face13.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover13p244 : Certified face13.2 face13.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover13p245 : Certified face13.2 face13.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover13d241 : Certified face13.2 face13.1 1 7 256 :=
  merge 1 7 256 cover13p242 cover13p243 cover13p244 cover13p245

private theorem cover13p246 : Certified face13.2 face13.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover13p247 : Certified face13.2 face13.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover13d235 : Certified face13.2 face13.1 1 3 128 :=
  merge 1 3 128 cover13d236 cover13d241 cover13p246 cover13p247

private theorem cover13p248 : Certified face13.2 face13.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover13p249 : Certified face13.2 face13.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover13d221 : Certified face13.2 face13.1 1 1 64 :=
  merge 1 1 64 cover13d222 cover13d235 cover13p248 cover13p249

private theorem cover13p250 : Certified face13.2 face13.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover13p251 : Certified face13.2 face13.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover13p252 : Certified face13.2 face13.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover13d220 : Certified face13.2 face13.1 1 1 32 :=
  merge 1 1 32 cover13d221 cover13p250 cover13p251 cover13p252

private theorem cover13p253 : Certified face13.2 face13.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover13p254 : Certified face13.2 face13.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover13p255 : Certified face13.2 face13.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover13d219 : Certified face13.2 face13.1 1 1 16 :=
  merge 1 1 16 cover13d220 cover13p253 cover13p254 cover13p255

private theorem cover13p256 : Certified face13.2 face13.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover13p257 : Certified face13.2 face13.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover13p258 : Certified face13.2 face13.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover13d218 : Certified face13.2 face13.1 1 1 8 :=
  merge 1 1 8 cover13d219 cover13p256 cover13p257 cover13p258

private theorem cover13p259 : Certified face13.2 face13.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover13p260 : Certified face13.2 face13.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover13p261 : Certified face13.2 face13.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover13d217 : Certified face13.2 face13.1 1 1 4 :=
  merge 1 1 4 cover13d218 cover13p259 cover13p260 cover13p261

private theorem cover13p262 : Certified face13.2 face13.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover13p263 : Certified face13.2 face13.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover13p264 : Certified face13.2 face13.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover13d216 : Certified face13.2 face13.1 1 1 2 :=
  merge 1 1 2 cover13d217 cover13p262 cover13p263 cover13p264

private theorem cover13d0 : Certified face13.2 face13.1 0 0 1 :=
  merge 0 0 1 cover13d1 cover13d154 cover13d199 cover13d216

theorem cover13 : Certified face13.2 face13.1 0 0 1 := cover13d0

end Page.Affine.Box
