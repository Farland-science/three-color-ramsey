module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover21p2 : Certified face21.2 face21.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover21p3 : Certified face21.2 face21.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover21p4 : Certified face21.2 face21.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover21p6 : Certified face21.2 face21.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover21p7 : Certified face21.2 face21.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover21p8 : Certified face21.2 face21.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover21p10 : Certified face21.2 face21.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover21p12 : Certified face21.2 face21.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.box (-15) (-5) 64) (.box (-13) (-7) 64) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover21p13 : Certified face21.2 face21.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover21p14 : Certified face21.2 face21.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover21p16 : Certified face21.2 face21.1 (-11) (-3) 64 :=
  ⟨(.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)),by decide +kernel⟩

private theorem cover21p17 : Certified face21.2 face21.1 (-11) (-1) 64 :=
  ⟨(.split (.split (.box (-47) (-7) 256) (.box (-47) (-5) 256) (.box (-45) (-7) 256) (.box (-45) (-5) 256)) (.box (-23) (-1) 128) (.split (.box (-43) (-7) 256) (.box (-43) (-5) 256) (.box (-41) (-7) 256) (.box (-41) (-5) 256)) (.split (.box (-43) (-3) 256) (.box (-43) (-1) 256) (.box (-41) (-3) 256) (.box (-41) (-1) 256))),by decide +kernel⟩

private theorem cover21p18 : Certified face21.2 face21.1 (-9) (-3) 64 :=
  ⟨(.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))),by decide +kernel⟩

private theorem cover21p19 : Certified face21.2 face21.1 (-9) (-1) 64 :=
  ⟨(.split (.split (.box (-39) (-7) 256) (.box (-39) (-5) 256) (.box (-37) (-7) 256) (.box (-37) (-5) 256)) (.split (.box (-39) (-3) 256) (.box (-39) (-1) 256) (.box (-37) (-3) 256) (.box (-37) (-1) 256)) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.split (.box (-35) (-3) 256) (.box (-35) (-1) 256) (.box (-33) (-3) 256) (.box (-33) (-1) 256))),by decide +kernel⟩

private theorem cover21d15 : Certified face21.2 face21.1 (-5) (-1) 32 :=
  merge (-5) (-1) 32 cover21p16 cover21p17 cover21p18 cover21p19

private theorem cover21d11 : Certified face21.2 face21.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover21p12 cover21p13 cover21p14 cover21d15

private theorem cover21p20 : Certified face21.2 face21.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover21p22 : Certified face21.2 face21.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover21p24 : Certified face21.2 face21.1 (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.box (-13) (-7) 128) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover21p25 : Certified face21.2 face21.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.split (.box (-31) (-3) 256) (.box (-31) (-1) 256) (.split (.box (-59) (-7) 512) (.box (-59) (-5) 512) (.box (-57) (-7) 512) (.box (-57) (-5) 512)) (.box (-29) (-1) 256)) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.split (.box (-55) (-7) 512) (.box (-55) (-5) 512) (.box (-53) (-7) 512) (.box (-53) (-5) 512)) (.box (-27) (-1) 256) (.split (.box (-51) (-7) 512) (.box (-51) (-5) 512) (.box (-49) (-7) 512) (.box (-49) (-5) 512)) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover21p26 : Certified face21.2 face21.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover21p28 : Certified face21.2 face21.1 (-11) (-3) 128 :=
  ⟨(.split (.box (-23) (-7) 256) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.box (-21) (-7) 256) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover21p29 : Certified face21.2 face21.1 (-11) (-1) 128 :=
  ⟨(.split (.split (.box (-47) (-7) 512) (.box (-47) (-5) 512) (.box (-45) (-7) 512) (.box (-45) (-5) 512)) (.box (-23) (-1) 256) (.split (.box (-43) (-7) 512) (.box (-43) (-5) 512) (.box (-41) (-7) 512) (.box (-41) (-5) 512)) (.split (.box (-43) (-3) 512) (.box (-43) (-1) 512) (.box (-41) (-3) 512) (.box (-41) (-1) 512))),by decide +kernel⟩

private theorem cover21p30 : Certified face21.2 face21.1 (-9) (-3) 128 :=
  ⟨(.split (.box (-19) (-7) 256) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.box (-17) (-7) 256) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem cover21p31 : Certified face21.2 face21.1 (-9) (-1) 128 :=
  ⟨(.split (.split (.box (-39) (-7) 512) (.box (-39) (-5) 512) (.box (-37) (-7) 512) (.box (-37) (-5) 512)) (.split (.box (-39) (-3) 512) (.box (-39) (-1) 512) (.box (-37) (-3) 512) (.box (-37) (-1) 512)) (.split (.box (-35) (-7) 512) (.split (.box (-71) (-11) 1024) (.box (-71) (-9) 1024) (.box (-69) (-11) 1024) (.box (-69) (-9) 1024)) (.box (-33) (-7) 512) (.split (.box (-67) (-11) 1024) (.box (-67) (-9) 1024) (.box (-65) (-11) 1024) (.box (-65) (-9) 1024))) (.split (.split (.box (-71) (-7) 1024) (.box (-71) (-5) 1024) (.box (-69) (-7) 1024) (.box (-69) (-5) 1024)) (.box (-35) (-1) 512) (.split (.box (-67) (-7) 1024) (.box (-67) (-5) 1024) (.box (-65) (-7) 1024) (.box (-65) (-5) 1024)) (.box (-33) (-1) 512))),by decide +kernel⟩

private theorem cover21d27 : Certified face21.2 face21.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover21p28 cover21p29 cover21p30 cover21p31

private theorem cover21d23 : Certified face21.2 face21.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover21p24 cover21p25 cover21p26 cover21d27

private theorem cover21p32 : Certified face21.2 face21.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover21p34 : Certified face21.2 face21.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover21p36 : Certified face21.2 face21.1 (-7) (-3) 128 :=
  ⟨(.split (.box (-15) (-7) 256) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.box (-13) (-7) 256) (.split (.box (-27) (-11) 512) (.box (-27) (-9) 512) (.box (-25) (-11) 512) (.box (-25) (-9) 512))),by decide +kernel⟩

private theorem cover21p38 : Certified face21.2 face21.1 (-15) (-3) 256 :=
  ⟨(.split (.box (-31) (-7) 512) (.split (.box (-63) (-11) 1024) (.box (-63) (-9) 1024) (.box (-61) (-11) 1024) (.box (-61) (-9) 1024)) (.box (-29) (-7) 512) (.split (.box (-59) (-11) 1024) (.box (-59) (-9) 1024) (.box (-57) (-11) 1024) (.box (-57) (-9) 1024))),by decide +kernel⟩

private theorem cover21p39 : Certified face21.2 face21.1 (-15) (-1) 256 :=
  ⟨(.split (.split (.box (-63) (-7) 1024) (.box (-63) (-5) 1024) (.box (-61) (-7) 1024) (.box (-61) (-5) 1024)) (.box (-31) (-1) 512) (.split (.box (-59) (-7) 1024) (.box (-59) (-5) 1024) (.split (.box (-115) (-15) 2048) (.box (-115) (-13) 2048) (.box (-113) (-15) 2048) (.box (-113) (-13) 2048)) (.box (-57) (-5) 1024)) (.split (.box (-59) (-3) 1024) (.box (-59) (-1) 1024) (.box (-57) (-3) 1024) (.box (-57) (-1) 1024))),by decide +kernel⟩

private theorem cover21p40 : Certified face21.2 face21.1 (-13) (-3) 256 :=
  ⟨(.split (.box (-27) (-7) 512) (.split (.box (-55) (-11) 1024) (.box (-55) (-9) 1024) (.box (-53) (-11) 1024) (.box (-53) (-9) 1024)) (.box (-25) (-7) 512) (.split (.box (-51) (-11) 1024) (.box (-51) (-9) 1024) (.box (-49) (-11) 1024) (.box (-49) (-9) 1024))),by decide +kernel⟩

private theorem cover21p42 : Certified face21.2 face21.1 (-27) (-3) 512 :=
  ⟨(.split (.split (.box (-111) (-15) 2048) (.box (-111) (-13) 2048) (.box (-109) (-15) 2048) (.box (-109) (-13) 2048)) (.split (.box (-111) (-11) 2048) (.box (-111) (-9) 2048) (.box (-109) (-11) 2048) (.box (-109) (-9) 2048)) (.split (.box (-107) (-15) 2048) (.box (-107) (-13) 2048) (.box (-105) (-15) 2048) (.box (-105) (-13) 2048)) (.split (.split (.box (-215) (-23) 4096) (.box (-215) (-21) 4096) (.box (-213) (-23) 4096) (.box (-213) (-21) 4096)) (.box (-107) (-9) 2048) (.split (.box (-211) (-23) 4096) (.box (-211) (-21) 4096) (.box (-209) (-23) 4096) (.box (-209) (-21) 4096)) (.split (.box (-211) (-19) 4096) (.box (-211) (-17) 4096) (.box (-209) (-19) 4096) (.box (-209) (-17) 4096)))),by decide +kernel⟩

private theorem cover21p43 : Certified face21.2 face21.1 (-27) (-1) 512 :=
  ⟨(.split (.box (-55) (-3) 1024) (.box (-55) (-1) 1024) (.box (-53) (-3) 1024) (.box (-53) (-1) 1024)),by decide +kernel⟩

private theorem cover21p45 : Certified face21.2 face21.1 (-51) (-7) 1024 :=
  ⟨(.split (.box (-103) (-15) 2048) (.box (-103) (-13) 2048) (.box (-101) (-15) 2048) (.box (-101) (-13) 2048)),by decide +kernel⟩

private theorem cover21p47 : Certified face21.2 face21.1 (-103) (-11) 2048 :=
  ⟨(.split (.box (-207) (-23) 4096) (.box (-207) (-21) 4096) (.box (-205) (-23) 4096) (.box (-205) (-21) 4096)),by decide +kernel⟩

private theorem cover21p48 : Certified face21.2 face21.1 (-103) (-9) 2048 :=
  ⟨(.split (.box (-207) (-19) 4096) (.box (-207) (-17) 4096) (.box (-205) (-19) 4096) (.box (-205) (-17) 4096)),by decide +kernel⟩

private theorem cover21p49 : Certified face21.2 face21.1 (-101) (-11) 2048 :=
  ⟨(.split (.box (-203) (-23) 4096) (.split (.box (-407) (-43) 8192) (.box (-407) (-41) 8192) (.box (-405) (-43) 8192) (.box (-405) (-41) 8192)) (.box (-201) (-23) 4096) (.split (.box (-403) (-43) 8192) (.box (-403) (-41) 8192) (.box (-401) (-43) 8192) (.box (-401) (-41) 8192))),by decide +kernel⟩

private theorem cover21p50 : Certified face21.2 face21.1 (-101) (-9) 2048 :=
  ⟨(.split (.box (-203) (-19) 4096) (.box (-203) (-17) 4096) (.split (.split (.box (-807) (-79) 16384) (.box (-807) (-77) 16384) (.box (-805) (-79) 16384) (.box (-805) (-77) 16384)) (.split (.box (-807) (-75) 16384) (.box (-807) (-73) 16384) (.box (-805) (-75) 16384) (.box (-805) (-73) 16384)) (.split (.box (-803) (-79) 16384) (.box (-803) (-77) 16384) (.box (-801) (-79) 16384) (.split (.box (-1603) (-155) 32768) (.box (-1603) (-153) 32768) (.box (-1601) (-155) 32768) (.box (-1601) (-153) 32768))) (.split (.box (-803) (-75) 16384) (.box (-803) (-73) 16384) (.split (.box (-1603) (-151) 32768) (.box (-1603) (-149) 32768) (.box (-1601) (-151) 32768) (.box (-1601) (-149) 32768)) (.box (-801) (-73) 16384))) (.box (-201) (-17) 4096)),by decide +kernel⟩

private theorem cover21d46 : Certified face21.2 face21.1 (-51) (-5) 1024 :=
  merge (-51) (-5) 1024 cover21p47 cover21p48 cover21p49 cover21p50

private theorem cover21p51 : Certified face21.2 face21.1 (-49) (-7) 1024 :=
  ⟨(.split (.box (-99) (-15) 2048) (.box (-99) (-13) 2048) (.box (-97) (-15) 2048) (.box (-97) (-13) 2048)),by decide +kernel⟩

private theorem cover21p53 : Certified face21.2 face21.1 (-99) (-11) 2048 :=
  ⟨(.split (.box (-199) (-23) 4096) (.split (.box (-399) (-43) 8192) (.box (-399) (-41) 8192) (.box (-397) (-43) 8192) (.box (-397) (-41) 8192)) (.box (-197) (-23) 4096) (.split (.box (-395) (-43) 8192) (.box (-395) (-41) 8192) (.box (-393) (-43) 8192) (.box (-393) (-41) 8192))),by decide +kernel⟩

private theorem cover21p56 : Certified face21.2 face21.1 (-399) (-39) 8192 :=
  ⟨(.split (.box (-799) (-79) 16384) (.split (.box (-1599) (-155) 32768) (.box (-1599) (-153) 32768) (.box (-1597) (-155) 32768) (.box (-1597) (-153) 32768)) (.box (-797) (-79) 16384) (.split (.box (-1595) (-155) 32768) (.box (-1595) (-153) 32768) (.box (-1593) (-155) 32768) (.split (.box (-3187) (-307) 65536) (.box (-3187) (-305) 65536) (.box (-3185) (-307) 65536) (.box (-3185) (-305) 65536)))),by decide +kernel⟩

private theorem cover21p57 : Certified face21.2 face21.1 (-399) (-37) 8192 :=
  ⟨(.split (.split (.box (-1599) (-151) 32768) (.box (-1599) (-149) 32768) (.box (-1597) (-151) 32768) (.box (-1597) (-149) 32768)) (.box (-799) (-73) 16384) (.split (.box (-1595) (-151) 32768) (.box (-1595) (-149) 32768) (.split (.box (-3187) (-303) 65536) (.box (-3187) (-301) 65536) (.box (-3185) (-303) 65536) (.box (-3185) (-301) 65536)) (.box (-1593) (-149) 32768)) (.box (-797) (-73) 16384)),by decide +kernel⟩

private theorem cover21p58 : Certified face21.2 face21.1 (-397) (-39) 8192 :=
  ⟨(.split (.box (-795) (-79) 16384) (.split (.box (-1591) (-155) 32768) (.split (.box (-3183) (-307) 65536) (.box (-3183) (-305) 65536) (.box (-3181) (-307) 65536) (.box (-3181) (-305) 65536)) (.box (-1589) (-155) 32768) (.split (.box (-3179) (-307) 65536) (.box (-3179) (-305) 65536) (.box (-3177) (-307) 65536) (.box (-3177) (-305) 65536))) (.box (-793) (-79) 16384) (.split (.box (-1587) (-155) 32768) (.split (.box (-3175) (-307) 65536) (.box (-3175) (-305) 65536) (.box (-3173) (-307) 65536) (.box (-3173) (-305) 65536)) (.box (-1585) (-155) 32768) (.box (-1585) (-153) 32768))),by decide +kernel⟩

private theorem cover21p59 : Certified face21.2 face21.1 (-397) (-37) 8192 :=
  ⟨(.split (.split (.split (.box (-3183) (-303) 65536) (.box (-3183) (-301) 65536) (.box (-3181) (-303) 65536) (.box (-3181) (-301) 65536)) (.box (-1591) (-149) 32768) (.split (.box (-3179) (-303) 65536) (.box (-3179) (-301) 65536) (.box (-3177) (-303) 65536) (.box (-3177) (-301) 65536)) (.box (-1589) (-149) 32768)) (.box (-795) (-73) 16384) (.split (.split (.box (-3175) (-303) 65536) (.box (-3175) (-301) 65536) (.box (-3173) (-303) 65536) (.box (-3173) (-301) 65536)) (.box (-1587) (-149) 32768) (.box (-1585) (-151) 32768) (.box (-1585) (-149) 32768)) (.box (-793) (-73) 16384)),by decide +kernel⟩

private theorem cover21d55 : Certified face21.2 face21.1 (-199) (-19) 4096 :=
  merge (-199) (-19) 4096 cover21p56 cover21p57 cover21p58 cover21p59

private theorem cover21p60 : Certified face21.2 face21.1 (-199) (-17) 4096 :=
  ⟨(.split (.box (-399) (-35) 8192) (.box (-399) (-33) 8192) (.box (-397) (-35) 8192) (.box (-397) (-33) 8192)),by decide +kernel⟩

private theorem cover21p61 : Certified face21.2 face21.1 (-197) (-19) 4096 :=
  ⟨(.split (.split (.box (-791) (-79) 16384) (.split (.box (-1583) (-155) 32768) (.box (-1583) (-153) 32768) (.box (-1581) (-155) 32768) (.box (-1581) (-153) 32768)) (.box (-789) (-79) 16384) (.split (.box (-1579) (-155) 32768) (.box (-1579) (-153) 32768) (.box (-1577) (-155) 32768) (.box (-1577) (-153) 32768))) (.split (.split (.box (-1583) (-151) 32768) (.box (-1583) (-149) 32768) (.box (-1581) (-151) 32768) (.box (-1581) (-149) 32768)) (.box (-791) (-73) 16384) (.split (.box (-1579) (-151) 32768) (.box (-1579) (-149) 32768) (.box (-1577) (-151) 32768) (.box (-1577) (-149) 32768)) (.box (-789) (-73) 16384)) (.split (.box (-787) (-79) 16384) (.box (-787) (-77) 16384) (.box (-785) (-79) 16384) (.box (-785) (-77) 16384)) (.split (.box (-787) (-75) 16384) (.box (-787) (-73) 16384) (.box (-785) (-75) 16384) (.box (-785) (-73) 16384))),by decide +kernel⟩

private theorem cover21p62 : Certified face21.2 face21.1 (-197) (-17) 4096 :=
  ⟨(.split (.box (-395) (-35) 8192) (.box (-395) (-33) 8192) (.box (-393) (-35) 8192) (.box (-393) (-33) 8192)),by decide +kernel⟩

private theorem cover21d54 : Certified face21.2 face21.1 (-99) (-9) 2048 :=
  merge (-99) (-9) 2048 cover21d55 cover21p60 cover21p61 cover21p62

private theorem cover21p63 : Certified face21.2 face21.1 (-97) (-11) 2048 :=
  ⟨(.split (.box (-195) (-23) 4096) (.box (-195) (-21) 4096) (.box (-193) (-23) 4096) (.box (-193) (-21) 4096)),by decide +kernel⟩

private theorem cover21p64 : Certified face21.2 face21.1 (-97) (-9) 2048 :=
  ⟨(.split (.split (.split (.box (-783) (-79) 16384) (.box (-783) (-77) 16384) (.box (-781) (-79) 16384) (.box (-781) (-77) 16384)) (.split (.box (-783) (-75) 16384) (.box (-783) (-73) 16384) (.box (-781) (-75) 16384) (.box (-781) (-73) 16384)) (.box (-389) (-39) 8192) (.box (-389) (-37) 8192)) (.box (-195) (-17) 4096) (.box (-193) (-19) 4096) (.box (-193) (-17) 4096)),by decide +kernel⟩

private theorem cover21d52 : Certified face21.2 face21.1 (-49) (-5) 1024 :=
  merge (-49) (-5) 1024 cover21p53 cover21d54 cover21p63 cover21p64

private theorem cover21d44 : Certified face21.2 face21.1 (-25) (-3) 512 :=
  merge (-25) (-3) 512 cover21p45 cover21d46 cover21p51 cover21d52

private theorem cover21p65 : Certified face21.2 face21.1 (-25) (-1) 512 :=
  ⟨(.split (.split (.box (-103) (-7) 2048) (.box (-103) (-5) 2048) (.box (-101) (-7) 2048) (.box (-101) (-5) 2048)) (.box (-51) (-1) 1024) (.split (.box (-99) (-7) 2048) (.box (-99) (-5) 2048) (.box (-97) (-7) 2048) (.box (-97) (-5) 2048)) (.box (-49) (-1) 1024)),by decide +kernel⟩

private theorem cover21d41 : Certified face21.2 face21.1 (-13) (-1) 256 :=
  merge (-13) (-1) 256 cover21p42 cover21p43 cover21d44 cover21p65

private theorem cover21d37 : Certified face21.2 face21.1 (-7) (-1) 128 :=
  merge (-7) (-1) 128 cover21p38 cover21p39 cover21p40 cover21d41

private theorem cover21p66 : Certified face21.2 face21.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.box (-23) (-9) 512) (.box (-21) (-11) 512) (.box (-21) (-9) 512)) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover21p68 : Certified face21.2 face21.1 (-11) (-3) 256 :=
  ⟨(.split (.box (-23) (-7) 512) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.box (-21) (-7) 512) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.box (-41) (-11) 1024) (.box (-41) (-9) 1024))),by decide +kernel⟩

private theorem cover21p70 : Certified face21.2 face21.1 (-23) (-3) 512 :=
  ⟨(.split (.split (.box (-95) (-15) 2048) (.box (-95) (-13) 2048) (.box (-93) (-15) 2048) (.box (-93) (-13) 2048)) (.split (.split (.box (-191) (-23) 4096) (.box (-191) (-21) 4096) (.box (-189) (-23) 4096) (.box (-189) (-21) 4096)) (.split (.box (-191) (-19) 4096) (.box (-191) (-17) 4096) (.box (-189) (-19) 4096) (.box (-189) (-17) 4096)) (.split (.box (-187) (-23) 4096) (.box (-187) (-21) 4096) (.box (-185) (-23) 4096) (.box (-185) (-21) 4096)) (.box (-93) (-9) 2048)) (.split (.box (-91) (-15) 2048) (.box (-91) (-13) 2048) (.box (-89) (-15) 2048) (.box (-89) (-13) 2048)) (.split (.box (-91) (-11) 2048) (.box (-91) (-9) 2048) (.box (-89) (-11) 2048) (.box (-89) (-9) 2048))),by decide +kernel⟩

private theorem cover21p71 : Certified face21.2 face21.1 (-23) (-1) 512 :=
  ⟨(.split (.split (.box (-95) (-7) 2048) (.box (-95) (-5) 2048) (.box (-93) (-7) 2048) (.box (-93) (-5) 2048)) (.box (-47) (-1) 1024) (.box (-45) (-3) 1024) (.box (-45) (-1) 1024)),by decide +kernel⟩

private theorem cover21p72 : Certified face21.2 face21.1 (-21) (-3) 512 :=
  ⟨(.split (.split (.box (-87) (-15) 2048) (.box (-87) (-13) 2048) (.box (-85) (-15) 2048) (.box (-85) (-13) 2048)) (.split (.box (-87) (-11) 2048) (.box (-87) (-9) 2048) (.box (-85) (-11) 2048) (.box (-85) (-9) 2048)) (.box (-41) (-7) 1024) (.box (-41) (-5) 1024)),by decide +kernel⟩

private theorem cover21p73 : Certified face21.2 face21.1 (-21) (-1) 512 :=
  ⟨(.split (.box (-43) (-3) 1024) (.box (-43) (-1) 1024) (.box (-41) (-3) 1024) (.box (-41) (-1) 1024)),by decide +kernel⟩

private theorem cover21d69 : Certified face21.2 face21.1 (-11) (-1) 256 :=
  merge (-11) (-1) 256 cover21p70 cover21p71 cover21p72 cover21p73

private theorem cover21p74 : Certified face21.2 face21.1 (-9) (-3) 256 :=
  ⟨(.split (.box (-19) (-7) 512) (.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.box (-37) (-11) 1024) (.box (-37) (-9) 1024)) (.box (-17) (-7) 512) (.split (.box (-35) (-11) 1024) (.box (-35) (-9) 1024) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))),by decide +kernel⟩

private theorem cover21p75 : Certified face21.2 face21.1 (-9) (-1) 256 :=
  ⟨(.split (.split (.box (-39) (-7) 1024) (.box (-39) (-5) 1024) (.box (-37) (-7) 1024) (.box (-37) (-5) 1024)) (.box (-19) (-1) 512) (.split (.box (-35) (-7) 1024) (.box (-35) (-5) 1024) (.box (-33) (-7) 1024) (.box (-33) (-5) 1024)) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover21d67 : Certified face21.2 face21.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover21p68 cover21d69 cover21p74 cover21p75

private theorem cover21d35 : Certified face21.2 face21.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover21p36 cover21d37 cover21p66 cover21d67

private theorem cover21p76 : Certified face21.2 face21.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover21p78 : Certified face21.2 face21.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover21p80 : Certified face21.2 face21.1 (-7) (-3) 256 :=
  ⟨(.split (.box (-15) (-7) 512) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.box (-25) (-11) 1024) (.box (-25) (-9) 1024))),by decide +kernel⟩

private theorem cover21p81 : Certified face21.2 face21.1 (-7) (-1) 256 :=
  ⟨(.split (.split (.box (-31) (-7) 1024) (.box (-31) (-5) 1024) (.box (-29) (-7) 1024) (.box (-29) (-5) 1024)) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.box (-25) (-7) 1024) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover21p82 : Certified face21.2 face21.1 (-5) (-3) 256 :=
  ⟨(.split (.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)) (.split (.box (-23) (-11) 1024) (.box (-23) (-9) 1024) (.box (-21) (-11) 1024) (.box (-21) (-9) 1024)) (.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)) (.split (.box (-19) (-11) 1024) (.box (-19) (-9) 1024) (.box (-17) (-11) 1024) (.box (-17) (-9) 1024))),by decide +kernel⟩

private theorem cover21p83 : Certified face21.2 face21.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.box (-17) (-7) 1024) (.box (-17) (-5) 1024)) (.box (-9) (-1) 512)),by decide +kernel⟩

private theorem cover21d79 : Certified face21.2 face21.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover21p80 cover21p81 cover21p82 cover21p83

private theorem cover21p84 : Certified face21.2 face21.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover21p86 : Certified face21.2 face21.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.box (-15) (-9) 1024) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover21p87 : Certified face21.2 face21.1 (-3) (-1) 256 :=
  ⟨(.split (.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)) (.box (-7) (-1) 512) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem cover21p88 : Certified face21.2 face21.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover21p90 : Certified face21.2 face21.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.box (-5) (-5) 1024)),by decide +kernel⟩

private theorem cover21p91 : Certified face21.2 face21.1 (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.box (-19) (-9) 4096) (.box (-17) (-11) 4096) (.box (-17) (-9) 4096))) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.split (.box (-19) (-7) 4096) (.box (-19) (-5) 4096) (.box (-17) (-7) 4096) (.box (-17) (-5) 4096)) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover21p92 : Certified face21.2 face21.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.box (-3) (-5) 1024) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover21p94 : Certified face21.2 face21.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.split (.box (-31) (-19) 8192) (.box (-31) (-17) 8192) (.box (-29) (-19) 8192) (.box (-29) (-17) 8192)) (.box (-13) (-11) 4096) (.split (.box (-27) (-19) 8192) (.box (-27) (-17) 8192) (.box (-25) (-19) 8192) (.box (-25) (-17) 8192))) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover21p97 : Certified face21.2 face21.1 (-15) (-7) 4096 :=
  ⟨(.split (.box (-31) (-15) 8192) (.box (-31) (-13) 8192) (.box (-29) (-15) 8192) (.box (-29) (-13) 8192)),by decide +kernel⟩

private theorem cover21p98 : Certified face21.2 face21.1 (-15) (-5) 4096 :=
  ⟨(.box (-15) (-5) 4096),by decide +kernel⟩

private theorem cover21p100 : Certified face21.2 face21.1 (-27) (-15) 8192 :=
  ⟨(.split (.box (-55) (-31) 16384) (.box (-55) (-29) 16384) (.box (-53) (-31) 16384) (.box (-53) (-29) 16384)),by decide +kernel⟩

private theorem cover21p101 : Certified face21.2 face21.1 (-27) (-13) 8192 :=
  ⟨(.split (.box (-55) (-27) 16384) (.box (-55) (-25) 16384) (.box (-53) (-27) 16384) (.box (-53) (-25) 16384)),by decide +kernel⟩

private theorem cover21p102 : Certified face21.2 face21.1 (-25) (-15) 8192 :=
  ⟨(.split (.box (-51) (-31) 16384) (.split (.box (-103) (-59) 32768) (.box (-103) (-57) 32768) (.box (-101) (-59) 32768) (.box (-101) (-57) 32768)) (.box (-49) (-31) 16384) (.box (-49) (-29) 16384)),by decide +kernel⟩

private theorem cover21p103 : Certified face21.2 face21.1 (-25) (-13) 8192 :=
  ⟨(.split (.split (.box (-103) (-55) 32768) (.box (-103) (-53) 32768) (.box (-101) (-55) 32768) (.box (-101) (-53) 32768)) (.split (.box (-103) (-51) 32768) (.box (-103) (-49) 32768) (.box (-101) (-51) 32768) (.box (-101) (-49) 32768)) (.split (.box (-99) (-55) 32768) (.box (-99) (-53) 32768) (.box (-97) (-55) 32768) (.box (-97) (-53) 32768)) (.split (.split (.box (-199) (-103) 65536) (.box (-199) (-101) 65536) (.box (-197) (-103) 65536) (.box (-197) (-101) 65536)) (.box (-99) (-49) 32768) (.box (-97) (-51) 32768) (.split (.box (-195) (-99) 65536) (.box (-195) (-97) 65536) (.box (-193) (-99) 65536) (.box (-193) (-97) 65536)))),by decide +kernel⟩

private theorem cover21d99 : Certified face21.2 face21.1 (-13) (-7) 4096 :=
  merge (-13) (-7) 4096 cover21p100 cover21p101 cover21p102 cover21p103

private theorem cover21p104 : Certified face21.2 face21.1 (-13) (-5) 4096 :=
  ⟨(.split (.box (-27) (-11) 8192) (.box (-27) (-9) 8192) (.split (.box (-51) (-23) 16384) (.box (-51) (-21) 16384) (.split (.box (-99) (-47) 32768) (.box (-99) (-45) 32768) (.split (.box (-195) (-95) 65536) (.box (-195) (-93) 65536) (.box (-193) (-95) 65536) (.box (-193) (-93) 65536)) (.box (-97) (-45) 32768)) (.box (-49) (-21) 16384)) (.box (-25) (-9) 8192)),by decide +kernel⟩

private theorem cover21d96 : Certified face21.2 face21.1 (-7) (-3) 2048 :=
  merge (-7) (-3) 2048 cover21p97 cover21p98 cover21d99 cover21p104

private theorem cover21p105 : Certified face21.2 face21.1 (-7) (-1) 2048 :=
  ⟨(.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)),by decide +kernel⟩

private theorem cover21p107 : Certified face21.2 face21.1 (-11) (-7) 4096 :=
  ⟨(.split (.box (-23) (-15) 8192) (.split (.box (-47) (-27) 16384) (.split (.box (-95) (-51) 32768) (.box (-95) (-49) 32768) (.box (-93) (-51) 32768) (.box (-93) (-49) 32768)) (.box (-45) (-27) 16384) (.box (-45) (-25) 16384)) (.box (-21) (-15) 8192) (.box (-21) (-13) 8192)),by decide +kernel⟩

private theorem cover21p109 : Certified face21.2 face21.1 (-23) (-11) 8192 :=
  ⟨(.split (.split (.split (.box (-191) (-95) 65536) (.box (-191) (-93) 65536) (.box (-189) (-95) 65536) (.box (-189) (-93) 65536)) (.split (.box (-191) (-91) 65536) (.box (-191) (-89) 65536) (.box (-189) (-91) 65536) (.box (-189) (-89) 65536)) (.box (-93) (-47) 32768) (.box (-93) (-45) 32768)) (.split (.box (-95) (-43) 32768) (.box (-95) (-41) 32768) (.split (.box (-187) (-87) 65536) (.box (-187) (-85) 65536) (.box (-185) (-87) 65536) (.box (-185) (-85) 65536)) (.box (-93) (-41) 32768)) (.box (-45) (-23) 16384) (.split (.box (-91) (-43) 32768) (.box (-91) (-41) 32768) (.box (-89) (-43) 32768) (.box (-89) (-41) 32768))),by decide +kernel⟩

private theorem cover21p110 : Certified face21.2 face21.1 (-23) (-9) 8192 :=
  ⟨(.split (.box (-47) (-19) 16384) (.box (-47) (-17) 16384) (.split (.box (-91) (-39) 32768) (.box (-91) (-37) 32768) (.box (-89) (-39) 32768) (.box (-89) (-37) 32768)) (.box (-45) (-17) 16384)),by decide +kernel⟩

private theorem cover21p111 : Certified face21.2 face21.1 (-21) (-11) 8192 :=
  ⟨(.box (-21) (-11) 8192),by decide +kernel⟩

private theorem cover21p112 : Certified face21.2 face21.1 (-21) (-9) 8192 :=
  ⟨(.split (.box (-43) (-19) 16384) (.split (.box (-87) (-35) 32768) (.box (-87) (-33) 32768) (.box (-85) (-35) 32768) (.box (-85) (-33) 32768)) (.box (-41) (-19) 16384) (.box (-41) (-17) 16384)),by decide +kernel⟩

private theorem cover21d108 : Certified face21.2 face21.1 (-11) (-5) 4096 :=
  merge (-11) (-5) 4096 cover21p109 cover21p110 cover21p111 cover21p112

private theorem cover21p113 : Certified face21.2 face21.1 (-9) (-7) 4096 :=
  ⟨(.box (-9) (-7) 4096),by decide +kernel⟩

private theorem cover21p114 : Certified face21.2 face21.1 (-9) (-5) 4096 :=
  ⟨(.box (-9) (-5) 4096),by decide +kernel⟩

private theorem cover21d106 : Certified face21.2 face21.1 (-5) (-3) 2048 :=
  merge (-5) (-3) 2048 cover21p107 cover21d108 cover21p113 cover21p114

private theorem cover21p116 : Certified face21.2 face21.1 (-11) (-3) 4096 :=
  ⟨(.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.split (.box (-43) (-15) 16384) (.box (-43) (-13) 16384) (.box (-41) (-15) 16384) (.box (-41) (-13) 16384)) (.split (.box (-43) (-11) 16384) (.box (-43) (-9) 16384) (.box (-41) (-11) 16384) (.box (-41) (-9) 16384))),by decide +kernel⟩

private theorem cover21p117 : Certified face21.2 face21.1 (-11) (-1) 4096 :=
  ⟨(.split (.box (-23) (-3) 8192) (.box (-23) (-1) 8192) (.box (-21) (-3) 8192) (.box (-21) (-1) 8192)),by decide +kernel⟩

private theorem cover21p118 : Certified face21.2 face21.1 (-9) (-3) 4096 :=
  ⟨(.split (.box (-19) (-7) 8192) (.split (.box (-39) (-11) 16384) (.box (-39) (-9) 16384) (.box (-37) (-11) 16384) (.box (-37) (-9) 16384)) (.box (-17) (-7) 8192) (.box (-17) (-5) 8192)),by decide +kernel⟩

private theorem cover21p119 : Certified face21.2 face21.1 (-9) (-1) 4096 :=
  ⟨(.split (.split (.box (-39) (-7) 16384) (.box (-39) (-5) 16384) (.box (-37) (-7) 16384) (.box (-37) (-5) 16384)) (.box (-19) (-1) 8192) (.split (.box (-35) (-7) 16384) (.box (-35) (-5) 16384) (.box (-33) (-7) 16384) (.box (-33) (-5) 16384)) (.split (.box (-35) (-3) 16384) (.box (-35) (-1) 16384) (.box (-33) (-3) 16384) (.box (-33) (-1) 16384))),by decide +kernel⟩

private theorem cover21d115 : Certified face21.2 face21.1 (-5) (-1) 2048 :=
  merge (-5) (-1) 2048 cover21p116 cover21p117 cover21p118 cover21p119

private theorem cover21d95 : Certified face21.2 face21.1 (-3) (-1) 1024 :=
  merge (-3) (-1) 1024 cover21d96 cover21p105 cover21d106 cover21d115

private theorem cover21p120 : Certified face21.2 face21.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover21p121 : Certified face21.2 face21.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.split (.box (-15) (-3) 8192) (.box (-15) (-1) 8192) (.box (-13) (-3) 8192) (.box (-13) (-1) 8192)) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover21d93 : Certified face21.2 face21.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover21p94 cover21d95 cover21p120 cover21p121

private theorem cover21d89 : Certified face21.2 face21.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover21p90 cover21p91 cover21p92 cover21d93

private theorem cover21d85 : Certified face21.2 face21.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover21p86 cover21p87 cover21p88 cover21d89

private theorem cover21d77 : Certified face21.2 face21.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover21p78 cover21d79 cover21p84 cover21d85

private theorem cover21d33 : Certified face21.2 face21.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover21p34 cover21d35 cover21p76 cover21d77

private theorem cover21d21 : Certified face21.2 face21.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover21p22 cover21d23 cover21p32 cover21d33

private theorem cover21d9 : Certified face21.2 face21.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover21p10 cover21d11 cover21p20 cover21d21

private theorem cover21d5 : Certified face21.2 face21.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover21p6 cover21p7 cover21p8 cover21d9

private theorem cover21d1 : Certified face21.2 face21.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover21p2 cover21p3 cover21p4 cover21d5

private theorem cover21p123 : Certified face21.2 face21.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover21p124 : Certified face21.2 face21.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover21p126 : Certified face21.2 face21.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.box (-5) 1 16) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover21p127 : Certified face21.2 face21.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover21p129 : Certified face21.2 face21.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.split (.box (-27) 1 128) (.box (-27) 3 128) (.box (-25) 1 128) (.box (-25) 3 128)) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover21p130 : Certified face21.2 face21.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover21p133 : Certified face21.2 face21.1 (-7) 1 64 :=
  ⟨(.split (.split (.box (-31) 1 256) (.box (-31) 3 256) (.box (-29) 1 256) (.box (-29) 3 256)) (.split (.box (-31) 5 256) (.box (-31) 7 256) (.box (-29) 5 256) (.box (-29) 7 256)) (.split (.box (-27) 1 256) (.box (-27) 3 256) (.box (-25) 1 256) (.box (-25) 3 256)) (.split (.box (-27) 5 256) (.box (-27) 7 256) (.split (.box (-51) 9 512) (.box (-51) 11 512) (.box (-49) 9 512) (.box (-49) 11 512)) (.box (-25) 7 256))),by decide +kernel⟩

private theorem cover21p134 : Certified face21.2 face21.1 (-7) 3 64 :=
  ⟨(.box (-7) 3 64),by decide +kernel⟩

private theorem cover21p135 : Certified face21.2 face21.1 (-5) 1 64 :=
  ⟨(.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.split (.box (-47) 9 512) (.box (-47) 11 512) (.box (-45) 9 512) (.box (-45) 11 512)) (.box (-23) 7 256) (.split (.box (-43) 9 512) (.box (-43) 11 512) (.box (-41) 9 512) (.box (-41) 11 512)) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.split (.box (-39) 9 512) (.box (-39) 11 512) (.box (-37) 9 512) (.box (-37) 11 512)) (.box (-19) 7 256) (.split (.box (-35) 9 512) (.box (-35) 11 512) (.box (-33) 9 512) (.box (-33) 11 512)) (.box (-17) 7 256))),by decide +kernel⟩

private theorem cover21p136 : Certified face21.2 face21.1 (-5) 3 64 :=
  ⟨(.box (-5) 3 64),by decide +kernel⟩

private theorem cover21d132 : Certified face21.2 face21.1 (-3) 1 32 :=
  merge (-3) 1 32 cover21p133 cover21p134 cover21p135 cover21p136

private theorem cover21p137 : Certified face21.2 face21.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover21p140 : Certified face21.2 face21.1 (-7) 1 128 :=
  ⟨(.split (.box (-15) 1 256) (.box (-15) 3 256) (.split (.box (-27) 1 512) (.box (-27) 3 512) (.box (-25) 1 512) (.box (-25) 3 512)) (.box (-13) 3 256)),by decide +kernel⟩

private theorem cover21p141 : Certified face21.2 face21.1 (-7) 3 128 :=
  ⟨(.split (.split (.box (-31) 9 512) (.box (-31) 11 512) (.box (-29) 9 512) (.box (-29) 11 512)) (.box (-15) 7 256) (.split (.box (-27) 9 512) (.box (-27) 11 512) (.box (-25) 9 512) (.split (.box (-51) 21 1024) (.box (-51) 23 1024) (.box (-49) 21 1024) (.box (-49) 23 1024))) (.box (-13) 7 256)),by decide +kernel⟩

private theorem cover21p142 : Certified face21.2 face21.1 (-5) 1 128 :=
  ⟨(.split (.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)) (.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.split (.box (-35) 5 1024) (.box (-35) 7 1024) (.box (-33) 5 1024) (.box (-33) 7 1024))) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))),by decide +kernel⟩

private theorem cover21p143 : Certified face21.2 face21.1 (-5) 3 128 :=
  ⟨(.split (.split (.box (-23) 9 512) (.split (.box (-47) 21 1024) (.box (-47) 23 1024) (.box (-45) 21 1024) (.box (-45) 23 1024)) (.box (-21) 9 512) (.split (.box (-43) 21 1024) (.box (-43) 23 1024) (.box (-41) 21 1024) (.box (-41) 23 1024))) (.split (.box (-23) 13 512) (.box (-23) 15 512) (.box (-21) 13 512) (.box (-21) 15 512)) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.split (.box (-19) 13 512) (.box (-19) 15 512) (.box (-17) 13 512) (.box (-17) 15 512))),by decide +kernel⟩

private theorem cover21d139 : Certified face21.2 face21.1 (-3) 1 64 :=
  merge (-3) 1 64 cover21p140 cover21p141 cover21p142 cover21p143

private theorem cover21p144 : Certified face21.2 face21.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover21p148 : Certified face21.2 face21.1 (-15) 1 512 :=
  ⟨(.split (.box (-31) 1 1024) (.box (-31) 3 1024) (.box (-29) 1 1024) (.box (-29) 3 1024)),by decide +kernel⟩

private theorem cover21p149 : Certified face21.2 face21.1 (-15) 3 512 :=
  ⟨(.split (.box (-31) 5 1024) (.box (-31) 7 1024) (.box (-29) 5 1024) (.split (.box (-59) 13 2048) (.box (-59) 15 2048) (.box (-57) 13 2048) (.box (-57) 15 2048))),by decide +kernel⟩

private theorem cover21p150 : Certified face21.2 face21.1 (-13) 1 512 :=
  ⟨(.box (-13) 1 512),by decide +kernel⟩

private theorem cover21p152 : Certified face21.2 face21.1 (-27) 5 1024 :=
  ⟨(.split (.box (-55) 9 2048) (.box (-55) 11 2048) (.box (-53) 9 2048) (.split (.box (-107) 21 4096) (.box (-107) 23 4096) (.box (-105) 21 4096) (.box (-105) 23 4096))),by decide +kernel⟩

private theorem cover21p153 : Certified face21.2 face21.1 (-27) 7 1024 :=
  ⟨(.split (.box (-55) 13 2048) (.box (-55) 15 2048) (.split (.box (-107) 25 4096) (.box (-107) 27 4096) (.box (-105) 25 4096) (.box (-105) 27 4096)) (.box (-53) 15 2048)),by decide +kernel⟩

private theorem cover21p155 : Certified face21.2 face21.1 (-51) 9 2048 :=
  ⟨(.box (-51) 9 2048),by decide +kernel⟩

private theorem cover21p156 : Certified face21.2 face21.1 (-51) 11 2048 :=
  ⟨(.split (.box (-103) 21 4096) (.box (-103) 23 4096) (.box (-101) 21 4096) (.split (.box (-203) 45 8192) (.box (-203) 47 8192) (.split (.box (-403) 89 16384) (.box (-403) 91 16384) (.box (-401) 89 16384) (.box (-401) 91 16384)) (.split (.box (-403) 93 16384) (.box (-403) 95 16384) (.box (-401) 93 16384) (.box (-401) 95 16384)))),by decide +kernel⟩

private theorem cover21p157 : Certified face21.2 face21.1 (-49) 9 2048 :=
  ⟨(.box (-49) 9 2048),by decide +kernel⟩

private theorem cover21p158 : Certified face21.2 face21.1 (-49) 11 2048 :=
  ⟨(.split (.box (-99) 21 4096) (.split (.split (.box (-399) 89 16384) (.box (-399) 91 16384) (.box (-397) 89 16384) (.box (-397) 91 16384)) (.split (.box (-399) 93 16384) (.box (-399) 95 16384) (.box (-397) 93 16384) (.box (-397) 95 16384)) (.split (.box (-395) 89 16384) (.box (-395) 91 16384) (.box (-393) 89 16384) (.box (-393) 91 16384)) (.split (.box (-395) 93 16384) (.box (-395) 95 16384) (.box (-393) 93 16384) (.box (-393) 95 16384))) (.box (-97) 21 4096) (.split (.box (-195) 45 8192) (.box (-195) 47 8192) (.box (-193) 45 8192) (.box (-193) 47 8192))),by decide +kernel⟩

private theorem cover21d154 : Certified face21.2 face21.1 (-25) 5 1024 :=
  merge (-25) 5 1024 cover21p155 cover21p156 cover21p157 cover21p158

private theorem cover21p159 : Certified face21.2 face21.1 (-25) 7 1024 :=
  ⟨(.split (.split (.box (-103) 25 4096) (.box (-103) 27 4096) (.split (.box (-203) 49 8192) (.box (-203) 51 8192) (.box (-201) 49 8192) (.box (-201) 51 8192)) (.box (-101) 27 4096)) (.box (-51) 15 2048) (.split (.split (.box (-199) 49 8192) (.box (-199) 51 8192) (.box (-197) 49 8192) (.box (-197) 51 8192)) (.box (-99) 27 4096) (.split (.box (-195) 49 8192) (.box (-195) 51 8192) (.box (-193) 49 8192) (.box (-193) 51 8192)) (.box (-97) 27 4096)) (.box (-49) 15 2048)),by decide +kernel⟩

private theorem cover21d151 : Certified face21.2 face21.1 (-13) 3 512 :=
  merge (-13) 3 512 cover21p152 cover21p153 cover21d154 cover21p159

private theorem cover21d147 : Certified face21.2 face21.1 (-7) 1 256 :=
  merge (-7) 1 256 cover21p148 cover21p149 cover21p150 cover21d151

private theorem cover21p160 : Certified face21.2 face21.1 (-7) 3 256 :=
  ⟨(.split (.split (.box (-31) 9 1024) (.box (-31) 11 1024) (.box (-29) 9 1024) (.box (-29) 11 1024)) (.box (-15) 7 512) (.split (.box (-27) 9 1024) (.box (-27) 11 1024) (.box (-25) 9 1024) (.box (-25) 11 1024)) (.box (-13) 7 512)),by decide +kernel⟩

private theorem cover21p161 : Certified face21.2 face21.1 (-5) 1 256 :=
  ⟨(.split (.box (-11) 1 512) (.split (.split (.box (-47) 9 2048) (.split (.box (-95) 21 4096) (.box (-95) 23 4096) (.box (-93) 21 4096) (.box (-93) 23 4096)) (.box (-45) 9 2048) (.box (-45) 11 2048)) (.split (.split (.box (-95) 25 4096) (.box (-95) 27 4096) (.box (-93) 25 4096) (.box (-93) 27 4096)) (.box (-47) 15 2048) (.box (-45) 13 2048) (.box (-45) 15 2048)) (.box (-21) 5 1024) (.box (-21) 7 1024)) (.box (-9) 1 512) (.box (-9) 3 512)),by decide +kernel⟩

private theorem cover21p162 : Certified face21.2 face21.1 (-5) 3 256 :=
  ⟨(.split (.split (.box (-23) 9 1024) (.box (-23) 11 1024) (.box (-21) 9 1024) (.box (-21) 11 1024)) (.box (-11) 7 512) (.split (.box (-19) 9 1024) (.box (-19) 11 1024) (.box (-17) 9 1024) (.box (-17) 11 1024)) (.box (-9) 7 512)),by decide +kernel⟩

private theorem cover21d146 : Certified face21.2 face21.1 (-3) 1 128 :=
  merge (-3) 1 128 cover21d147 cover21p160 cover21p161 cover21p162

private theorem cover21p163 : Certified face21.2 face21.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.box (-5) 7 256)),by decide +kernel⟩

private theorem cover21p165 : Certified face21.2 face21.1 (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.box (-5) 3 512)),by decide +kernel⟩

private theorem cover21p166 : Certified face21.2 face21.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem cover21p168 : Certified face21.2 face21.1 (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem cover21p169 : Certified face21.2 face21.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover21p171 : Certified face21.2 face21.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.split (.box (-19) 1 8192) (.box (-19) 3 8192) (.split (.box (-35) 1 16384) (.box (-35) 3 16384) (.split (.box (-67) 1 32768) (.box (-67) 3 32768) (.box (-65) 1 32768) (.box (-65) 3 32768)) (.box (-33) 3 16384)) (.box (-17) 3 8192)) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem cover21p172 : Certified face21.2 face21.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover21p175 : Certified face21.2 face21.1 (-7) 1 4096 :=
  ⟨(.split (.split (.box (-31) 1 16384) (.split (.box (-63) 5 32768) (.box (-63) 7 32768) (.box (-61) 5 32768) (.box (-61) 7 32768)) (.box (-29) 1 16384) (.box (-29) 3 16384)) (.split (.split (.box (-63) 9 32768) (.box (-63) 11 32768) (.box (-61) 9 32768) (.box (-61) 11 32768)) (.box (-31) 7 16384) (.split (.box (-59) 9 32768) (.box (-59) 11 32768) (.box (-57) 9 32768) (.box (-57) 11 32768)) (.split (.box (-59) 13 32768) (.box (-59) 15 32768) (.box (-57) 13 32768) (.box (-57) 15 32768))) (.box (-13) 1 8192) (.split (.box (-27) 5 16384) (.box (-27) 7 16384) (.box (-25) 5 16384) (.box (-25) 7 16384))),by decide +kernel⟩

private theorem cover21p177 : Certified face21.2 face21.1 (-15) 5 8192 :=
  ⟨(.split (.box (-31) 9 16384) (.box (-31) 11 16384) (.split (.box (-59) 17 32768) (.box (-59) 19 32768) (.box (-57) 17 32768) (.box (-57) 19 32768)) (.box (-29) 11 16384)),by decide +kernel⟩

private theorem cover21p178 : Certified face21.2 face21.1 (-15) 7 8192 :=
  ⟨(.box (-15) 7 8192),by decide +kernel⟩

private theorem cover21p179 : Certified face21.2 face21.1 (-13) 5 8192 :=
  ⟨(.split (.split (.box (-55) 17 32768) (.box (-55) 19 32768) (.box (-53) 17 32768) (.box (-53) 19 32768)) (.split (.split (.box (-111) 41 65536) (.box (-111) 43 65536) (.box (-109) 41 65536) (.box (-109) 43 65536)) (.box (-55) 23 32768) (.box (-53) 21 32768) (.split (.box (-107) 45 65536) (.box (-107) 47 65536) (.box (-105) 45 65536) (.box (-105) 47 65536))) (.box (-25) 9 16384) (.split (.box (-51) 21 32768) (.box (-51) 23 32768) (.box (-49) 21 32768) (.box (-49) 23 32768))),by decide +kernel⟩

private theorem cover21p181 : Certified face21.2 face21.1 (-27) 13 16384 :=
  ⟨(.split (.box (-55) 25 32768) (.box (-55) 27 32768) (.split (.box (-107) 49 65536) (.box (-107) 51 65536) (.box (-105) 49 65536) (.box (-105) 51 65536)) (.box (-53) 27 32768)),by decide +kernel⟩

private theorem cover21p182 : Certified face21.2 face21.1 (-27) 15 16384 :=
  ⟨(.box (-27) 15 16384),by decide +kernel⟩

private theorem cover21p183 : Certified face21.2 face21.1 (-25) 13 16384 :=
  ⟨(.split (.split (.box (-103) 49 65536) (.box (-103) 51 65536) (.box (-101) 49 65536) (.box (-101) 51 65536)) (.split (.box (-103) 53 65536) (.box (-103) 55 65536) (.box (-101) 53 65536) (.box (-101) 55 65536)) (.box (-49) 25 32768) (.box (-49) 27 32768)),by decide +kernel⟩

private theorem cover21p184 : Certified face21.2 face21.1 (-25) 15 16384 :=
  ⟨(.split (.split (.box (-103) 57 65536) (.box (-103) 59 65536) (.split (.box (-203) 113 131072) (.box (-203) 115 131072) (.box (-201) 113 131072) (.box (-201) 115 131072)) (.box (-101) 59 65536)) (.box (-51) 31 32768) (.split (.box (-99) 57 65536) (.split (.box (-199) 117 131072) (.box (-199) 119 131072) (.box (-197) 117 131072) (.box (-197) 119 131072)) (.box (-97) 57 65536) (.box (-97) 59 65536)) (.split (.split (.box (-199) 121 131072) (.box (-199) 123 131072) (.box (-197) 121 131072) (.box (-197) 123 131072)) (.box (-99) 63 65536) (.box (-97) 61 65536) (.split (.box (-195) 125 131072) (.box (-195) 127 131072) (.box (-193) 125 131072) (.box (-193) 127 131072)))),by decide +kernel⟩

private theorem cover21d180 : Certified face21.2 face21.1 (-13) 7 8192 :=
  merge (-13) 7 8192 cover21p181 cover21p182 cover21p183 cover21p184

private theorem cover21d176 : Certified face21.2 face21.1 (-7) 3 4096 :=
  merge (-7) 3 4096 cover21p177 cover21p178 cover21p179 cover21d180

private theorem cover21p185 : Certified face21.2 face21.1 (-5) 1 4096 :=
  ⟨(.box (-5) 1 4096),by decide +kernel⟩

private theorem cover21p186 : Certified face21.2 face21.1 (-5) 3 4096 :=
  ⟨(.split (.box (-11) 5 8192) (.split (.box (-23) 13 16384) (.split (.box (-47) 29 32768) (.split (.box (-95) 61 65536) (.box (-95) 63 65536) (.box (-93) 61 65536) (.box (-93) 63 65536)) (.box (-45) 29 32768) (.box (-45) 31 32768)) (.box (-21) 13 16384) (.box (-21) 15 16384)) (.box (-9) 5 8192) (.box (-9) 7 8192)),by decide +kernel⟩

private theorem cover21d174 : Certified face21.2 face21.1 (-3) 1 2048 :=
  merge (-3) 1 2048 cover21p175 cover21d176 cover21p185 cover21p186

private theorem cover21p188 : Certified face21.2 face21.1 (-7) 5 4096 :=
  ⟨(.split (.box (-15) 9 8192) (.box (-15) 11 8192) (.split (.box (-27) 17 16384) (.box (-27) 19 16384) (.split (.box (-51) 33 32768) (.box (-51) 35 32768) (.split (.box (-99) 65 65536) (.box (-99) 67 65536) (.split (.box (-195) 129 131072) (.box (-195) 131 131072) (.box (-193) 129 131072) (.box (-193) 131 131072)) (.box (-97) 67 65536)) (.box (-49) 35 32768)) (.box (-25) 19 16384)) (.box (-13) 11 8192)),by decide +kernel⟩

private theorem cover21p189 : Certified face21.2 face21.1 (-7) 7 4096 :=
  ⟨(.box (-7) 7 4096),by decide +kernel⟩

private theorem cover21p192 : Certified face21.2 face21.1 (-23) 17 16384 :=
  ⟨(.split (.split (.split (.box (-191) 129 131072) (.box (-191) 131 131072) (.box (-189) 129 131072) (.box (-189) 131 131072)) (.split (.box (-191) 133 131072) (.box (-191) 135 131072) (.box (-189) 133 131072) (.box (-189) 135 131072)) (.box (-93) 65 65536) (.box (-93) 67 65536)) (.split (.split (.box (-191) 137 131072) (.box (-191) 139 131072) (.box (-189) 137 131072) (.box (-189) 139 131072)) (.box (-95) 71 65536) (.split (.box (-187) 137 131072) (.box (-187) 139 131072) (.box (-185) 137 131072) (.box (-185) 139 131072)) (.split (.box (-187) 141 131072) (.box (-187) 143 131072) (.box (-185) 141 131072) (.box (-185) 143 131072))) (.box (-45) 33 32768) (.split (.box (-91) 69 65536) (.box (-91) 71 65536) (.box (-89) 69 65536) (.box (-89) 71 65536))),by decide +kernel⟩

private theorem cover21p193 : Certified face21.2 face21.1 (-23) 19 16384 :=
  ⟨(.split (.split (.box (-95) 73 65536) (.box (-95) 75 65536) (.split (.box (-187) 145 131072) (.box (-187) 147 131072) (.box (-185) 145 131072) (.box (-185) 147 131072)) (.box (-93) 75 65536)) (.box (-47) 39 32768) (.split (.split (.box (-183) 145 131072) (.box (-183) 147 131072) (.box (-181) 145 131072) (.box (-181) 147 131072)) (.split (.box (-183) 149 131072) (.box (-183) 151 131072) (.box (-181) 149 131072) (.box (-181) 151 131072)) (.box (-89) 73 65536) (.box (-89) 75 65536)) (.split (.split (.box (-183) 153 131072) (.box (-183) 155 131072) (.box (-181) 153 131072) (.box (-181) 155 131072)) (.box (-91) 79 65536) (.split (.box (-179) 153 131072) (.box (-179) 155 131072) (.box (-177) 153 131072) (.box (-177) 155 131072)) (.split (.box (-179) 157 131072) (.box (-179) 159 131072) (.box (-177) 157 131072) (.box (-177) 159 131072)))),by decide +kernel⟩

private theorem cover21p194 : Certified face21.2 face21.1 (-21) 17 16384 :=
  ⟨(.box (-21) 17 16384),by decide +kernel⟩

private theorem cover21p195 : Certified face21.2 face21.1 (-21) 19 16384 :=
  ⟨(.split (.box (-43) 37 32768) (.split (.box (-87) 77 65536) (.box (-87) 79 65536) (.box (-85) 77 65536) (.box (-85) 79 65536)) (.box (-41) 37 32768) (.box (-41) 39 32768)),by decide +kernel⟩

private theorem cover21d191 : Certified face21.2 face21.1 (-11) 9 8192 :=
  merge (-11) 9 8192 cover21p192 cover21p193 cover21p194 cover21p195

private theorem cover21p197 : Certified face21.2 face21.1 (-23) 21 16384 :=
  ⟨(.split (.box (-47) 41 32768) (.box (-47) 43 32768) (.split (.box (-91) 81 65536) (.box (-91) 83 65536) (.box (-89) 81 65536) (.box (-89) 83 65536)) (.box (-45) 43 32768)),by decide +kernel⟩

private theorem cover21p198 : Certified face21.2 face21.1 (-23) 23 16384 :=
  ⟨(.box (-23) 23 16384),by decide +kernel⟩

private theorem cover21p199 : Certified face21.2 face21.1 (-21) 21 16384 :=
  ⟨(.split (.split (.split (.box (-175) 161 131072) (.box (-175) 163 131072) (.box (-173) 161 131072) (.box (-173) 163 131072)) (.box (-87) 83 65536) (.box (-85) 81 65536) (.box (-85) 83 65536)) (.split (.box (-87) 85 65536) (.box (-87) 87 65536) (.box (-85) 85 65536) (.box (-85) 87 65536)) (.box (-41) 41 32768) (.split (.box (-83) 85 65536) (.box (-83) 87 65536) (.box (-81) 85 65536) (.box (-81) 87 65536))),by decide +kernel⟩

private theorem cover21p200 : Certified face21.2 face21.1 (-21) 23 16384 :=
  ⟨(.split (.split (.box (-87) 89 65536) (.box (-87) 91 65536) (.box (-85) 89 65536) (.box (-85) 91 65536)) (.box (-43) 47 32768) (.split (.box (-83) 89 65536) (.box (-83) 91 65536) (.box (-81) 89 65536) (.box (-81) 91 65536)) (.split (.box (-83) 93 65536) (.box (-83) 95 65536) (.box (-81) 93 65536) (.box (-81) 95 65536))),by decide +kernel⟩

private theorem cover21d196 : Certified face21.2 face21.1 (-11) 11 8192 :=
  merge (-11) 11 8192 cover21p197 cover21p198 cover21p199 cover21p200

private theorem cover21p201 : Certified face21.2 face21.1 (-9) 9 8192 :=
  ⟨(.box (-9) 9 8192),by decide +kernel⟩

private theorem cover21p202 : Certified face21.2 face21.1 (-9) 11 8192 :=
  ⟨(.split (.box (-19) 21 16384) (.split (.box (-39) 45 32768) (.split (.box (-79) 93 65536) (.box (-79) 95 65536) (.box (-77) 93 65536) (.box (-77) 95 65536)) (.box (-37) 45 32768) (.box (-37) 47 32768)) (.box (-17) 21 16384) (.box (-17) 23 16384)),by decide +kernel⟩

private theorem cover21d190 : Certified face21.2 face21.1 (-5) 5 4096 :=
  merge (-5) 5 4096 cover21d191 cover21d196 cover21p201 cover21p202

private theorem cover21p204 : Certified face21.2 face21.1 (-11) 13 8192 :=
  ⟨(.split (.box (-23) 25 16384) (.box (-23) 27 16384) (.split (.box (-43) 49 32768) (.box (-43) 51 32768) (.box (-41) 49 32768) (.box (-41) 51 32768)) (.box (-21) 27 16384)),by decide +kernel⟩

private theorem cover21p205 : Certified face21.2 face21.1 (-11) 15 8192 :=
  ⟨(.box (-11) 15 8192),by decide +kernel⟩

private theorem cover21p206 : Certified face21.2 face21.1 (-9) 13 8192 :=
  ⟨(.split (.split (.split (.box (-79) 97 65536) (.box (-79) 99 65536) (.box (-77) 97 65536) (.box (-77) 99 65536)) (.box (-39) 51 32768) (.box (-37) 49 32768) (.box (-37) 51 32768)) (.split (.box (-39) 53 32768) (.box (-39) 55 32768) (.split (.box (-75) 105 65536) (.box (-75) 107 65536) (.box (-73) 105 65536) (.box (-73) 107 65536)) (.box (-37) 55 32768)) (.box (-17) 25 16384) (.split (.box (-35) 53 32768) (.box (-35) 55 32768) (.box (-33) 53 32768) (.box (-33) 55 32768))),by decide +kernel⟩

private theorem cover21p207 : Certified face21.2 face21.1 (-9) 15 8192 :=
  ⟨(.split (.split (.box (-39) 57 32768) (.box (-39) 59 32768) (.box (-37) 57 32768) (.box (-37) 59 32768)) (.box (-19) 31 16384) (.split (.box (-35) 57 32768) (.box (-35) 59 32768) (.box (-33) 57 32768) (.box (-33) 59 32768)) (.split (.box (-35) 61 32768) (.box (-35) 63 32768) (.box (-33) 61 32768) (.box (-33) 63 32768))),by decide +kernel⟩

private theorem cover21d203 : Certified face21.2 face21.1 (-5) 7 4096 :=
  merge (-5) 7 4096 cover21p204 cover21p205 cover21p206 cover21p207

private theorem cover21d187 : Certified face21.2 face21.1 (-3) 3 2048 :=
  merge (-3) 3 2048 cover21p188 cover21p189 cover21d190 cover21d203

private theorem cover21p208 : Certified face21.2 face21.1 (-1) 1 2048 :=
  ⟨(.split (.box (-3) 1 4096) (.box (-3) 3 4096) (.box (-1) 1 4096) (.box (-1) 3 4096)),by decide +kernel⟩

private theorem cover21p209 : Certified face21.2 face21.1 (-1) 3 2048 :=
  ⟨(.split (.box (-3) 5 4096) (.split (.box (-7) 13 8192) (.split (.box (-15) 29 16384) (.split (.box (-31) 61 32768) (.box (-31) 63 32768) (.box (-29) 61 32768) (.box (-29) 63 32768)) (.box (-13) 29 16384) (.box (-13) 31 16384)) (.box (-5) 13 8192) (.box (-5) 15 8192)) (.box (-1) 5 4096) (.box (-1) 7 4096)),by decide +kernel⟩

private theorem cover21d173 : Certified face21.2 face21.1 (-1) 1 1024 :=
  merge (-1) 1 1024 cover21d174 cover21d187 cover21p208 cover21p209

private theorem cover21p211 : Certified face21.2 face21.1 (-3) 5 2048 :=
  ⟨(.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.split (.box (-11) 17 8192) (.box (-11) 19 8192) (.split (.box (-19) 33 16384) (.box (-19) 35 16384) (.box (-17) 33 16384) (.box (-17) 35 16384)) (.box (-9) 19 8192)) (.box (-5) 11 4096)),by decide +kernel⟩

private theorem cover21p212 : Certified face21.2 face21.1 (-3) 7 2048 :=
  ⟨(.box (-3) 7 2048),by decide +kernel⟩

private theorem cover21p214 : Certified face21.2 face21.1 (-3) 9 4096 :=
  ⟨(.split (.split (.split (.box (-31) 65 32768) (.box (-31) 67 32768) (.box (-29) 65 32768) (.box (-29) 67 32768)) (.split (.box (-31) 69 32768) (.box (-31) 71 32768) (.box (-29) 69 32768) (.box (-29) 71 32768)) (.box (-13) 33 16384) (.box (-13) 35 16384)) (.split (.box (-15) 37 16384) (.box (-15) 39 16384) (.split (.box (-27) 73 32768) (.box (-27) 75 32768) (.box (-25) 73 32768) (.box (-25) 75 32768)) (.box (-13) 39 16384)) (.box (-5) 17 8192) (.split (.box (-11) 37 16384) (.box (-11) 39 16384) (.box (-9) 37 16384) (.box (-9) 39 16384))),by decide +kernel⟩

private theorem cover21p215 : Certified face21.2 face21.1 (-3) 11 4096 :=
  ⟨(.split (.split (.box (-15) 41 16384) (.box (-15) 43 16384) (.box (-13) 41 16384) (.box (-13) 43 16384)) (.box (-7) 23 8192) (.split (.split (.box (-23) 81 32768) (.box (-23) 83 32768) (.box (-21) 81 32768) (.box (-21) 83 32768)) (.box (-11) 43 16384) (.box (-9) 41 16384) (.box (-9) 43 16384)) (.split (.box (-11) 45 16384) (.box (-11) 47 16384) (.box (-9) 45 16384) (.box (-9) 47 16384))),by decide +kernel⟩

private theorem cover21p216 : Certified face21.2 face21.1 (-1) 9 4096 :=
  ⟨(.box (-1) 9 4096),by decide +kernel⟩

private theorem cover21p217 : Certified face21.2 face21.1 (-1) 11 4096 :=
  ⟨(.split (.box (-3) 21 8192) (.split (.box (-7) 45 16384) (.box (-7) 47 16384) (.box (-5) 45 16384) (.box (-5) 47 16384)) (.box (-1) 21 8192) (.box (-1) 23 8192)),by decide +kernel⟩

private theorem cover21d213 : Certified face21.2 face21.1 (-1) 5 2048 :=
  merge (-1) 5 2048 cover21p214 cover21p215 cover21p216 cover21p217

private theorem cover21p219 : Certified face21.2 face21.1 (-3) 13 4096 :=
  ⟨(.split (.box (-7) 25 8192) (.box (-7) 27 8192) (.split (.box (-11) 49 16384) (.box (-11) 51 16384) (.box (-9) 49 16384) (.box (-9) 51 16384)) (.split (.box (-11) 53 16384) (.box (-11) 55 16384) (.box (-9) 53 16384) (.box (-9) 55 16384))),by decide +kernel⟩

private theorem cover21p220 : Certified face21.2 face21.1 (-3) 15 4096 :=
  ⟨(.split (.box (-7) 29 8192) (.box (-7) 31 8192) (.box (-5) 29 8192) (.box (-5) 31 8192)),by decide +kernel⟩

private theorem cover21p221 : Certified face21.2 face21.1 (-1) 13 4096 :=
  ⟨(.split (.split (.box (-7) 49 16384) (.box (-7) 51 16384) (.box (-5) 49 16384) (.box (-5) 51 16384)) (.split (.box (-7) 53 16384) (.box (-7) 55 16384) (.box (-5) 53 16384) (.box (-5) 55 16384)) (.box (-1) 25 8192) (.split (.box (-3) 53 16384) (.box (-3) 55 16384) (.box (-1) 53 16384) (.box (-1) 55 16384))),by decide +kernel⟩

private theorem cover21p222 : Certified face21.2 face21.1 (-1) 15 4096 :=
  ⟨(.split (.split (.box (-7) 57 16384) (.box (-7) 59 16384) (.box (-5) 57 16384) (.box (-5) 59 16384)) (.split (.box (-7) 61 16384) (.box (-7) 63 16384) (.box (-5) 61 16384) (.box (-5) 63 16384)) (.split (.box (-3) 57 16384) (.box (-3) 59 16384) (.box (-1) 57 16384) (.box (-1) 59 16384)) (.split (.split (.box (-7) 121 32768) (.box (-7) 123 32768) (.box (-5) 121 32768) (.box (-5) 123 32768)) (.split (.box (-7) 125 32768) (.box (-7) 127 32768) (.box (-5) 125 32768) (.box (-5) 127 32768)) (.box (-1) 61 16384) (.box (-1) 63 16384))),by decide +kernel⟩

private theorem cover21d218 : Certified face21.2 face21.1 (-1) 7 2048 :=
  merge (-1) 7 2048 cover21p219 cover21p220 cover21p221 cover21p222

private theorem cover21d210 : Certified face21.2 face21.1 (-1) 3 1024 :=
  merge (-1) 3 1024 cover21p211 cover21p212 cover21d213 cover21d218

private theorem cover21d170 : Certified face21.2 face21.1 (-1) 1 512 :=
  merge (-1) 1 512 cover21p171 cover21p172 cover21d173 cover21d210

private theorem cover21p224 : Certified face21.2 face21.1 (-3) 5 1024 :=
  ⟨(.box (-3) 5 1024),by decide +kernel⟩

private theorem cover21p225 : Certified face21.2 face21.1 (-3) 7 1024 :=
  ⟨(.box (-3) 7 1024),by decide +kernel⟩

private theorem cover21p227 : Certified face21.2 face21.1 (-3) 9 2048 :=
  ⟨(.box (-3) 9 2048),by decide +kernel⟩

private theorem cover21p228 : Certified face21.2 face21.1 (-3) 11 2048 :=
  ⟨(.box (-3) 11 2048),by decide +kernel⟩

private theorem cover21p230 : Certified face21.2 face21.1 (-3) 17 4096 :=
  ⟨(.box (-3) 17 4096),by decide +kernel⟩

private theorem cover21p231 : Certified face21.2 face21.1 (-3) 19 4096 :=
  ⟨(.box (-3) 19 4096),by decide +kernel⟩

private theorem cover21p232 : Certified face21.2 face21.1 (-1) 17 4096 :=
  ⟨(.split (.box (-3) 33 8192) (.box (-3) 35 8192) (.split (.split (.box (-7) 129 32768) (.box (-7) 131 32768) (.box (-5) 129 32768) (.box (-5) 131 32768)) (.box (-3) 67 16384) (.split (.box (-3) 129 32768) (.box (-3) 131 32768) (.box (-1) 129 32768) (.box (-1) 131 32768)) (.split (.box (-3) 133 32768) (.box (-3) 135 32768) (.box (-1) 133 32768) (.box (-1) 135 32768))) (.split (.box (-3) 69 16384) (.box (-3) 71 16384) (.split (.box (-3) 137 32768) (.box (-3) 139 32768) (.box (-1) 137 32768) (.box (-1) 139 32768)) (.split (.box (-3) 141 32768) (.box (-3) 143 32768) (.box (-1) 141 32768) (.box (-1) 143 32768)))),by decide +kernel⟩

private theorem cover21p233 : Certified face21.2 face21.1 (-1) 19 4096 :=
  ⟨(.split (.box (-3) 37 8192) (.box (-3) 39 8192) (.split (.box (-3) 73 16384) (.box (-3) 75 16384) (.split (.box (-3) 145 32768) (.box (-3) 147 32768) (.box (-1) 145 32768) (.box (-1) 147 32768)) (.box (-1) 75 16384)) (.split (.box (-3) 77 16384) (.box (-3) 79 16384) (.box (-1) 77 16384) (.box (-1) 79 16384))),by decide +kernel⟩

private theorem cover21d229 : Certified face21.2 face21.1 (-1) 9 2048 :=
  merge (-1) 9 2048 cover21p230 cover21p231 cover21p232 cover21p233

private theorem cover21p234 : Certified face21.2 face21.1 (-1) 11 2048 :=
  ⟨(.split (.box (-3) 21 4096) (.box (-3) 23 4096) (.split (.box (-3) 41 8192) (.box (-3) 43 8192) (.box (-1) 41 8192) (.box (-1) 43 8192)) (.box (-1) 23 4096)),by decide +kernel⟩

private theorem cover21d226 : Certified face21.2 face21.1 (-1) 5 1024 :=
  merge (-1) 5 1024 cover21p227 cover21p228 cover21d229 cover21p234

private theorem cover21p235 : Certified face21.2 face21.1 (-1) 7 1024 :=
  ⟨(.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.split (.box (-3) 25 4096) (.box (-3) 27 4096) (.box (-1) 25 4096) (.box (-1) 27 4096)) (.box (-1) 15 2048)),by decide +kernel⟩

private theorem cover21d223 : Certified face21.2 face21.1 (-1) 3 512 :=
  merge (-1) 3 512 cover21p224 cover21p225 cover21d226 cover21p235

private theorem cover21d167 : Certified face21.2 face21.1 (-1) 1 256 :=
  merge (-1) 1 256 cover21p168 cover21p169 cover21d170 cover21d223

private theorem cover21p236 : Certified face21.2 face21.1 (-1) 3 256 :=
  ⟨(.split (.box (-3) 5 512) (.box (-3) 7 512) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover21d164 : Certified face21.2 face21.1 (-1) 1 128 :=
  merge (-1) 1 128 cover21p165 cover21p166 cover21d167 cover21p236

private theorem cover21p237 : Certified face21.2 face21.1 (-1) 3 128 :=
  ⟨(.split (.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)) (.box (-3) 7 256) (.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))) (.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024)))),by decide +kernel⟩

private theorem cover21d145 : Certified face21.2 face21.1 (-1) 1 64 :=
  merge (-1) 1 64 cover21d146 cover21p163 cover21d164 cover21p237

private theorem cover21p238 : Certified face21.2 face21.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover21d138 : Certified face21.2 face21.1 (-1) 1 32 :=
  merge (-1) 1 32 cover21d139 cover21p144 cover21d145 cover21p238

private theorem cover21p239 : Certified face21.2 face21.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover21d131 : Certified face21.2 face21.1 (-1) 1 16 :=
  merge (-1) 1 16 cover21d132 cover21p137 cover21d138 cover21p239

private theorem cover21p240 : Certified face21.2 face21.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover21d128 : Certified face21.2 face21.1 (-1) 1 8 :=
  merge (-1) 1 8 cover21p129 cover21p130 cover21d131 cover21p240

private theorem cover21p241 : Certified face21.2 face21.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover21d125 : Certified face21.2 face21.1 (-1) 1 4 :=
  merge (-1) 1 4 cover21p126 cover21p127 cover21d128 cover21p241

private theorem cover21p242 : Certified face21.2 face21.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover21d122 : Certified face21.2 face21.1 (-1) 1 2 :=
  merge (-1) 1 2 cover21p123 cover21p124 cover21d125 cover21p242

private theorem cover21p244 : Certified face21.2 face21.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover21p246 : Certified face21.2 face21.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover21p248 : Certified face21.2 face21.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover21p250 : Certified face21.2 face21.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover21p251 : Certified face21.2 face21.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover21p252 : Certified face21.2 face21.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover21p253 : Certified face21.2 face21.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover21d249 : Certified face21.2 face21.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover21p250 cover21p251 cover21p252 cover21p253

private theorem cover21p254 : Certified face21.2 face21.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover21p255 : Certified face21.2 face21.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover21d247 : Certified face21.2 face21.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover21p248 cover21d249 cover21p254 cover21p255

private theorem cover21p256 : Certified face21.2 face21.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover21p257 : Certified face21.2 face21.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover21d245 : Certified face21.2 face21.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover21p246 cover21d247 cover21p256 cover21p257

private theorem cover21p258 : Certified face21.2 face21.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover21p259 : Certified face21.2 face21.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover21d243 : Certified face21.2 face21.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover21p244 cover21d245 cover21p258 cover21p259

private theorem cover21p268 : Certified face21.2 face21.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)) (.split (.box 1 13 4096) (.split (.box 1 29 8192) (.box 1 31 8192) (.box 3 29 8192) (.box 3 31 8192)) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover21p272 : Certified face21.2 face21.1 1 17 4096 :=
  ⟨(.split (.split (.box 1 65 16384) (.box 1 67 16384) (.box 3 65 16384) (.box 3 67 16384)) (.split (.split (.box 1 137 32768) (.box 1 139 32768) (.box 3 137 32768) (.box 3 139 32768)) (.split (.box 1 141 32768) (.box 1 143 32768) (.box 3 141 32768) (.box 3 143 32768)) (.box 3 69 16384) (.box 3 71 16384)) (.box 3 33 8192) (.box 3 35 8192)),by decide +kernel⟩

private theorem cover21p274 : Certified face21.2 face21.1 1 37 8192 :=
  ⟨(.split (.split (.box 1 145 32768) (.box 1 147 32768) (.box 3 145 32768) (.box 3 147 32768)) (.split (.box 1 149 32768) (.box 1 151 32768) (.box 3 149 32768) (.box 3 151 32768)) (.box 3 73 16384) (.split (.box 5 149 32768) (.box 5 151 32768) (.box 7 149 32768) (.box 7 151 32768))),by decide +kernel⟩

private theorem cover21p276 : Certified face21.2 face21.1 1 77 16384 :=
  ⟨(.split (.box 1 153 32768) (.box 1 155 32768) (.split (.box 5 305 65536) (.box 5 307 65536) (.box 7 305 65536) (.box 7 307 65536)) (.split (.box 5 309 65536) (.box 5 311 65536) (.box 7 309 65536) (.box 7 311 65536))),by decide +kernel⟩

private theorem cover21p277 : Certified face21.2 face21.1 1 79 16384 :=
  ⟨(.split (.box 1 157 32768) (.box 1 159 32768) (.box 3 157 32768) (.box 3 159 32768)),by decide +kernel⟩

private theorem cover21p278 : Certified face21.2 face21.1 3 77 16384 :=
  ⟨(.split (.box 5 153 32768) (.split (.box 9 309 65536) (.box 9 311 65536) (.box 11 309 65536) (.box 11 311 65536)) (.box 7 153 32768) (.box 7 155 32768)),by decide +kernel⟩

private theorem cover21p279 : Certified face21.2 face21.1 3 79 16384 :=
  ⟨(.split (.split (.box 9 313 65536) (.box 9 315 65536) (.box 11 313 65536) (.box 11 315 65536)) (.split (.box 9 317 65536) (.box 9 319 65536) (.box 11 317 65536) (.box 11 319 65536)) (.box 7 157 32768) (.split (.box 13 317 65536) (.box 13 319 65536) (.box 15 317 65536) (.box 15 319 65536))),by decide +kernel⟩

private theorem cover21d275 : Certified face21.2 face21.1 1 39 8192 :=
  merge 1 39 8192 cover21p276 cover21p277 cover21p278 cover21p279

private theorem cover21p280 : Certified face21.2 face21.1 3 37 8192 :=
  ⟨(.split (.box 5 73 16384) (.box 5 75 16384) (.box 7 73 16384) (.box 7 75 16384)),by decide +kernel⟩

private theorem cover21p281 : Certified face21.2 face21.1 3 39 8192 :=
  ⟨(.split (.box 5 77 16384) (.split (.box 9 157 32768) (.box 9 159 32768) (.box 11 157 32768) (.box 11 159 32768)) (.box 7 77 16384) (.box 7 79 16384)),by decide +kernel⟩

private theorem cover21d273 : Certified face21.2 face21.1 1 19 4096 :=
  merge 1 19 4096 cover21p274 cover21d275 cover21p280 cover21p281

private theorem cover21p282 : Certified face21.2 face21.1 3 17 4096 :=
  ⟨(.box 3 17 4096),by decide +kernel⟩

private theorem cover21p283 : Certified face21.2 face21.1 3 19 4096 :=
  ⟨(.split (.box 5 37 8192) (.box 5 39 8192) (.box 7 37 8192) (.box 7 39 8192)),by decide +kernel⟩

private theorem cover21d271 : Certified face21.2 face21.1 1 9 2048 :=
  merge 1 9 2048 cover21p272 cover21d273 cover21p282 cover21p283

private theorem cover21p287 : Certified face21.2 face21.1 1 81 16384 :=
  ⟨(.split (.box 1 161 32768) (.box 1 163 32768) (.box 3 161 32768) (.box 3 163 32768)),by decide +kernel⟩

private theorem cover21p288 : Certified face21.2 face21.1 1 83 16384 :=
  ⟨(.box 1 83 16384),by decide +kernel⟩

private theorem cover21p289 : Certified face21.2 face21.1 3 81 16384 :=
  ⟨(.split (.split (.box 9 321 65536) (.box 9 323 65536) (.box 11 321 65536) (.box 11 323 65536)) (.split (.box 9 325 65536) (.box 9 327 65536) (.box 11 325 65536) (.box 11 327 65536)) (.split (.box 13 321 65536) (.box 13 323 65536) (.box 15 321 65536) (.box 15 323 65536)) (.split (.box 13 325 65536) (.box 13 327 65536) (.box 15 325 65536) (.box 15 327 65536))),by decide +kernel⟩

private theorem cover21p290 : Certified face21.2 face21.1 3 83 16384 :=
  ⟨(.split (.box 5 165 32768) (.box 5 167 32768) (.split (.box 13 329 65536) (.box 13 331 65536) (.split (.box 29 657 131072) (.box 29 659 131072) (.box 31 657 131072) (.box 31 659 131072)) (.split (.box 29 661 131072) (.box 29 663 131072) (.box 31 661 131072) (.box 31 663 131072))) (.split (.box 13 333 65536) (.box 13 335 65536) (.split (.box 29 665 131072) (.box 29 667 131072) (.box 31 665 131072) (.box 31 667 131072)) (.split (.box 29 669 131072) (.box 29 671 131072) (.box 31 669 131072) (.box 31 671 131072)))),by decide +kernel⟩

private theorem cover21d286 : Certified face21.2 face21.1 1 41 8192 :=
  merge 1 41 8192 cover21p287 cover21p288 cover21p289 cover21p290

private theorem cover21p291 : Certified face21.2 face21.1 1 43 8192 :=
  ⟨(.split (.box 1 85 16384) (.box 1 87 16384) (.split (.box 5 169 32768) (.box 5 171 32768) (.split (.box 13 337 65536) (.box 13 339 65536) (.box 15 337 65536) (.box 15 339 65536)) (.split (.box 13 341 65536) (.box 13 343 65536) (.box 15 341 65536) (.box 15 343 65536))) (.split (.box 5 173 32768) (.box 5 175 32768) (.box 7 173 32768) (.box 7 175 32768))),by decide +kernel⟩

private theorem cover21p292 : Certified face21.2 face21.1 3 41 8192 :=
  ⟨(.split (.split (.box 9 161 32768) (.split (.box 17 325 65536) (.box 17 327 65536) (.box 19 325 65536) (.box 19 327 65536)) (.box 11 161 32768) (.box 11 163 32768)) (.split (.split (.box 17 329 65536) (.split (.box 33 661 131072) (.box 33 663 131072) (.box 35 661 131072) (.box 35 663 131072)) (.box 19 329 65536) (.box 19 331 65536)) (.split (.split (.box 33 665 131072) (.box 33 667 131072) (.box 35 665 131072) (.box 35 667 131072)) (.split (.box 33 669 131072) (.box 33 671 131072) (.box 35 669 131072) (.box 35 671 131072)) (.box 19 333 65536) (.box 19 335 65536)) (.box 11 165 32768) (.box 11 167 32768)) (.box 7 81 16384) (.box 7 83 16384)),by decide +kernel⟩

private theorem cover21p295 : Certified face21.2 face21.1 9 169 32768 :=
  ⟨(.split (.split (.box 33 673 131072) (.box 33 675 131072) (.box 35 673 131072) (.box 35 675 131072)) (.split (.box 33 677 131072) (.box 33 679 131072) (.split (.box 69 1353 262144) (.box 69 1355 262144) (.box 71 1353 262144) (.box 71 1355 262144)) (.split (.box 69 1357 262144) (.box 69 1359 262144) (.box 71 1357 262144) (.box 71 1359 262144))) (.split (.box 37 673 131072) (.box 37 675 131072) (.box 39 673 131072) (.box 39 675 131072)) (.split (.box 37 677 131072) (.split (.box 73 1357 262144) (.box 73 1359 262144) (.box 75 1357 262144) (.box 75 1359 262144)) (.box 39 677 131072) (.box 39 679 131072))),by decide +kernel⟩

private theorem cover21p297 : Certified face21.2 face21.1 17 341 65536 :=
  ⟨(.split (.box 33 681 131072) (.box 33 683 131072) (.split (.box 69 1361 262144) (.box 69 1363 262144) (.box 71 1361 262144) (.box 71 1363 262144)) (.box 35 683 131072)),by decide +kernel⟩

private theorem cover21p298 : Certified face21.2 face21.1 17 343 65536 :=
  ⟨(.split (.box 33 685 131072) (.box 33 687 131072) (.box 35 685 131072) (.box 35 687 131072)),by decide +kernel⟩

private theorem cover21p299 : Certified face21.2 face21.1 19 341 65536 :=
  ⟨(.split (.split (.box 73 1361 262144) (.box 73 1363 262144) (.box 75 1361 262144) (.box 75 1363 262144)) (.split (.box 73 1365 262144) (.box 73 1367 262144) (.box 75 1365 262144) (.box 75 1367 262144)) (.box 39 681 131072) (.split (.box 77 1365 262144) (.box 77 1367 262144) (.box 79 1365 262144) (.box 79 1367 262144))),by decide +kernel⟩

private theorem cover21p300 : Certified face21.2 face21.1 19 343 65536 :=
  ⟨(.split (.split (.box 73 1369 262144) (.box 73 1371 262144) (.box 75 1369 262144) (.box 75 1371 262144)) (.split (.box 73 1373 262144) (.box 73 1375 262144) (.box 75 1373 262144) (.box 75 1375 262144)) (.split (.box 77 1369 262144) (.box 77 1371 262144) (.box 79 1369 262144) (.box 79 1371 262144)) (.split (.box 77 1373 262144) (.box 77 1375 262144) (.box 79 1373 262144) (.box 79 1375 262144))),by decide +kernel⟩

private theorem cover21d296 : Certified face21.2 face21.1 9 171 32768 :=
  merge 9 171 32768 cover21p297 cover21p298 cover21p299 cover21p300

private theorem cover21p301 : Certified face21.2 face21.1 11 169 32768 :=
  ⟨(.split (.box 21 337 65536) (.box 21 339 65536) (.box 23 337 65536) (.box 23 339 65536)),by decide +kernel⟩

private theorem cover21p302 : Certified face21.2 face21.1 11 171 32768 :=
  ⟨(.split (.box 21 341 65536) (.split (.box 41 685 131072) (.box 41 687 131072) (.box 43 685 131072) (.box 43 687 131072)) (.box 23 341 65536) (.box 23 343 65536)),by decide +kernel⟩

private theorem cover21d294 : Certified face21.2 face21.1 5 85 16384 :=
  merge 5 85 16384 cover21p295 cover21d296 cover21p301 cover21p302

private theorem cover21p304 : Certified face21.2 face21.1 9 173 32768 :=
  ⟨(.split (.box 17 345 65536) (.box 17 347 65536) (.split (.split (.box 73 1377 262144) (.box 73 1379 262144) (.box 75 1377 262144) (.box 75 1379 262144)) (.box 37 691 131072) (.split (.box 77 1377 262144) (.box 77 1379 262144) (.box 79 1377 262144) (.box 79 1379 262144)) (.split (.box 77 1381 262144) (.box 77 1383 262144) (.box 79 1381 262144) (.box 79 1383 262144))) (.split (.box 37 693 131072) (.box 37 695 131072) (.split (.box 77 1385 262144) (.box 77 1387 262144) (.box 79 1385 262144) (.box 79 1387 262144)) (.split (.box 77 1389 262144) (.box 77 1391 262144) (.box 79 1389 262144) (.box 79 1391 262144)))),by decide +kernel⟩

private theorem cover21p305 : Certified face21.2 face21.1 9 175 32768 :=
  ⟨(.split (.box 17 349 65536) (.box 17 351 65536) (.split (.box 37 697 131072) (.box 37 699 131072) (.box 39 697 131072) (.box 39 699 131072)) (.box 19 351 65536)),by decide +kernel⟩

private theorem cover21p306 : Certified face21.2 face21.1 11 173 32768 :=
  ⟨(.split (.split (.split (.box 81 1377 262144) (.box 81 1379 262144) (.box 83 1377 262144) (.box 83 1379 262144)) (.split (.box 81 1381 262144) (.box 81 1383 262144) (.box 83 1381 262144) (.box 83 1383 262144)) (.box 43 689 131072) (.box 43 691 131072)) (.split (.split (.box 81 1385 262144) (.box 81 1387 262144) (.box 83 1385 262144) (.box 83 1387 262144)) (.split (.box 81 1389 262144) (.box 81 1391 262144) (.box 83 1389 262144) (.box 83 1391 262144)) (.box 43 693 131072) (.box 43 695 131072)) (.box 23 345 65536) (.box 23 347 65536)),by decide +kernel⟩

private theorem cover21p308 : Certified face21.2 face21.1 21 349 65536 :=
  ⟨(.split (.split (.box 81 1393 262144) (.box 81 1395 262144) (.box 83 1393 262144) (.box 83 1395 262144)) (.split (.box 81 1397 262144) (.box 81 1399 262144) (.box 83 1397 262144) (.box 83 1399 262144)) (.split (.box 85 1393 262144) (.box 85 1395 262144) (.box 87 1393 262144) (.box 87 1395 262144)) (.split (.box 85 1397 262144) (.box 85 1399 262144) (.box 87 1397 262144) (.box 87 1399 262144))),by decide +kernel⟩

private theorem cover21p309 : Certified face21.2 face21.1 21 351 65536 :=
  ⟨(.split (.split (.box 81 1401 262144) (.box 81 1403 262144) (.box 83 1401 262144) (.box 83 1403 262144)) (.box 41 703 131072) (.split (.box 85 1401 262144) (.box 85 1403 262144) (.box 87 1401 262144) (.box 87 1403 262144)) (.split (.box 85 1405 262144) (.box 85 1407 262144) (.box 87 1405 262144) (.box 87 1407 262144))),by decide +kernel⟩

private theorem cover21p310 : Certified face21.2 face21.1 23 349 65536 :=
  ⟨(.split (.box 45 697 131072) (.box 45 699 131072) (.box 47 697 131072) (.box 47 699 131072)),by decide +kernel⟩

private theorem cover21p311 : Certified face21.2 face21.1 23 351 65536 :=
  ⟨(.split (.box 45 701 131072) (.box 45 703 131072) (.box 47 701 131072) (.box 47 703 131072)),by decide +kernel⟩

private theorem cover21d307 : Certified face21.2 face21.1 11 175 32768 :=
  merge 11 175 32768 cover21p308 cover21p309 cover21p310 cover21p311

private theorem cover21d303 : Certified face21.2 face21.1 5 87 16384 :=
  merge 5 87 16384 cover21p304 cover21p305 cover21p306 cover21d307

private theorem cover21p312 : Certified face21.2 face21.1 7 85 16384 :=
  ⟨(.split (.box 13 169 32768) (.box 13 171 32768) (.box 15 169 32768) (.box 15 171 32768)),by decide +kernel⟩

private theorem cover21p313 : Certified face21.2 face21.1 7 87 16384 :=
  ⟨(.split (.box 13 173 32768) (.split (.box 25 349 65536) (.box 25 351 65536) (.box 27 349 65536) (.box 27 351 65536)) (.box 15 173 32768) (.box 15 175 32768)),by decide +kernel⟩

private theorem cover21d293 : Certified face21.2 face21.1 3 43 8192 :=
  merge 3 43 8192 cover21d294 cover21d303 cover21p312 cover21p313

private theorem cover21d285 : Certified face21.2 face21.1 1 21 4096 :=
  merge 1 21 4096 cover21d286 cover21p291 cover21p292 cover21d293

private theorem cover21p315 : Certified face21.2 face21.1 1 45 8192 :=
  ⟨(.split (.box 1 89 16384) (.box 1 91 16384) (.box 3 89 16384) (.box 3 91 16384)),by decide +kernel⟩

private theorem cover21p316 : Certified face21.2 face21.1 1 47 8192 :=
  ⟨(.box 1 47 8192),by decide +kernel⟩

private theorem cover21p318 : Certified face21.2 face21.1 5 89 16384 :=
  ⟨(.split (.split (.box 17 353 65536) (.box 17 355 65536) (.box 19 353 65536) (.box 19 355 65536)) (.box 9 179 32768) (.split (.split (.box 41 705 131072) (.box 41 707 131072) (.box 43 705 131072) (.box 43 707 131072)) (.split (.box 41 709 131072) (.box 41 711 131072) (.box 43 709 131072) (.box 43 711 131072)) (.split (.box 45 705 131072) (.box 45 707 131072) (.box 47 705 131072) (.box 47 707 131072)) (.split (.box 45 709 131072) (.box 45 711 131072) (.box 47 709 131072) (.box 47 711 131072))) (.split (.box 21 357 65536) (.box 21 359 65536) (.split (.box 45 713 131072) (.box 45 715 131072) (.box 47 713 131072) (.box 47 715 131072)) (.split (.box 45 717 131072) (.box 45 719 131072) (.box 47 717 131072) (.box 47 719 131072)))),by decide +kernel⟩

private theorem cover21p319 : Certified face21.2 face21.1 5 91 16384 :=
  ⟨(.split (.box 9 181 32768) (.box 9 183 32768) (.split (.box 21 361 65536) (.box 21 363 65536) (.box 23 361 65536) (.box 23 363 65536)) (.split (.box 21 365 65536) (.box 21 367 65536) (.box 23 365 65536) (.box 23 367 65536))),by decide +kernel⟩

private theorem cover21p320 : Certified face21.2 face21.1 7 89 16384 :=
  ⟨(.split (.split (.box 25 353 65536) (.box 25 355 65536) (.box 27 353 65536) (.box 27 355 65536)) (.split (.split (.box 49 713 131072) (.box 49 715 131072) (.box 51 713 131072) (.box 51 715 131072)) (.split (.box 49 717 131072) (.box 49 719 131072) (.box 51 717 131072) (.box 51 719 131072)) (.box 27 357 65536) (.box 27 359 65536)) (.box 15 177 32768) (.box 15 179 32768)),by decide +kernel⟩

private theorem cover21p321 : Certified face21.2 face21.1 7 91 16384 :=
  ⟨(.split (.split (.split (.box 49 721 131072) (.box 49 723 131072) (.box 51 721 131072) (.box 51 723 131072)) (.box 25 363 65536) (.box 27 361 65536) (.box 27 363 65536)) (.split (.box 25 365 65536) (.box 25 367 65536) (.box 27 365 65536) (.box 27 367 65536)) (.box 15 181 32768) (.box 15 183 32768)),by decide +kernel⟩

private theorem cover21d317 : Certified face21.2 face21.1 3 45 8192 :=
  merge 3 45 8192 cover21p318 cover21p319 cover21p320 cover21p321

private theorem cover21p322 : Certified face21.2 face21.1 3 47 8192 :=
  ⟨(.split (.split (.box 9 185 32768) (.box 9 187 32768) (.box 11 185 32768) (.box 11 187 32768)) (.box 5 95 16384) (.split (.split (.box 25 369 65536) (.box 25 371 65536) (.box 27 369 65536) (.box 27 371 65536)) (.split (.box 25 373 65536) (.box 25 375 65536) (.box 27 373 65536) (.box 27 375 65536)) (.split (.box 29 369 65536) (.box 29 371 65536) (.box 31 369 65536) (.box 31 371 65536)) (.split (.box 29 373 65536) (.box 29 375 65536) (.box 31 373 65536) (.box 31 375 65536))) (.split (.box 13 189 32768) (.box 13 191 32768) (.split (.box 29 377 65536) (.box 29 379 65536) (.box 31 377 65536) (.box 31 379 65536)) (.box 15 191 32768))),by decide +kernel⟩

private theorem cover21d314 : Certified face21.2 face21.1 1 23 4096 :=
  merge 1 23 4096 cover21p315 cover21p316 cover21d317 cover21p322

private theorem cover21p323 : Certified face21.2 face21.1 3 21 4096 :=
  ⟨(.split (.box 5 41 8192) (.split (.box 9 85 16384) (.box 9 87 16384) (.box 11 85 16384) (.box 11 87 16384)) (.box 7 41 8192) (.box 7 43 8192)),by decide +kernel⟩

private theorem cover21p324 : Certified face21.2 face21.1 3 23 4096 :=
  ⟨(.split (.split (.box 9 89 16384) (.box 9 91 16384) (.box 11 89 16384) (.box 11 91 16384)) (.split (.split (.box 17 185 32768) (.box 17 187 32768) (.box 19 185 32768) (.box 19 187 32768)) (.split (.box 17 189 32768) (.box 17 191 32768) (.box 19 189 32768) (.box 19 191 32768)) (.box 11 93 16384) (.box 11 95 16384)) (.box 7 45 8192) (.box 7 47 8192)),by decide +kernel⟩

private theorem cover21d284 : Certified face21.2 face21.1 1 11 2048 :=
  merge 1 11 2048 cover21d285 cover21d314 cover21p323 cover21p324

private theorem cover21p325 : Certified face21.2 face21.1 3 9 2048 :=
  ⟨(.split (.box 5 17 4096) (.box 5 19 4096) (.box 7 17 4096) (.box 7 19 4096)),by decide +kernel⟩

private theorem cover21p326 : Certified face21.2 face21.1 3 11 2048 :=
  ⟨(.split (.box 5 21 4096) (.box 5 23 4096) (.box 7 21 4096) (.box 7 23 4096)),by decide +kernel⟩

private theorem cover21d270 : Certified face21.2 face21.1 1 5 1024 :=
  merge 1 5 1024 cover21d271 cover21d284 cover21p325 cover21p326

private theorem cover21p329 : Certified face21.2 face21.1 1 25 4096 :=
  ⟨(.split (.box 1 49 8192) (.box 1 51 8192) (.split (.box 5 97 16384) (.box 5 99 16384) (.split (.box 13 193 32768) (.box 13 195 32768) (.box 15 193 32768) (.box 15 195 32768)) (.split (.box 13 197 32768) (.box 13 199 32768) (.box 15 197 32768) (.box 15 199 32768))) (.split (.box 5 101 16384) (.box 5 103 16384) (.box 7 101 16384) (.box 7 103 16384))),by decide +kernel⟩

private theorem cover21p330 : Certified face21.2 face21.1 1 27 4096 :=
  ⟨(.split (.box 1 53 8192) (.box 1 55 8192) (.split (.box 5 105 16384) (.box 5 107 16384) (.box 7 105 16384) (.box 7 107 16384)) (.box 3 55 8192)),by decide +kernel⟩

private theorem cover21p331 : Certified face21.2 face21.1 3 25 4096 :=
  ⟨(.split (.split (.split (.box 17 193 32768) (.box 17 195 32768) (.box 19 193 32768) (.box 19 195 32768)) (.split (.box 17 197 32768) (.box 17 199 32768) (.box 19 197 32768) (.box 19 199 32768)) (.box 11 97 16384) (.box 11 99 16384)) (.split (.split (.box 17 201 32768) (.box 17 203 32768) (.box 19 201 32768) (.box 19 203 32768)) (.box 9 103 16384) (.box 11 101 16384) (.box 11 103 16384)) (.box 7 49 8192) (.split (.box 13 101 16384) (.box 13 103 16384) (.box 15 101 16384) (.box 15 103 16384))),by decide +kernel⟩

private theorem cover21p332 : Certified face21.2 face21.1 3 27 4096 :=
  ⟨(.split (.split (.box 9 105 16384) (.box 9 107 16384) (.box 11 105 16384) (.box 11 107 16384)) (.split (.box 9 109 16384) (.box 9 111 16384) (.box 11 109 16384) (.box 11 111 16384)) (.split (.box 13 105 16384) (.box 13 107 16384) (.box 15 105 16384) (.box 15 107 16384)) (.split (.box 13 109 16384) (.box 13 111 16384) (.box 15 109 16384) (.box 15 111 16384))),by decide +kernel⟩

private theorem cover21d328 : Certified face21.2 face21.1 1 13 2048 :=
  merge 1 13 2048 cover21p329 cover21p330 cover21p331 cover21p332

private theorem cover21p333 : Certified face21.2 face21.1 1 15 2048 :=
  ⟨(.split (.split (.box 1 57 8192) (.box 1 59 8192) (.box 3 57 8192) (.box 3 59 8192)) (.box 1 31 4096) (.split (.box 5 57 8192) (.box 5 59 8192) (.split (.box 13 113 16384) (.box 13 115 16384) (.box 15 113 16384) (.box 15 115 16384)) (.split (.box 13 117 16384) (.box 13 119 16384) (.box 15 117 16384) (.box 15 119 16384))) (.split (.box 5 61 8192) (.box 5 63 8192) (.box 7 61 8192) (.box 7 63 8192))),by decide +kernel⟩

private theorem cover21p334 : Certified face21.2 face21.1 3 13 2048 :=
  ⟨(.split (.split (.box 9 49 8192) (.box 9 51 8192) (.box 11 49 8192) (.box 11 51 8192)) (.split (.box 9 53 8192) (.box 9 55 8192) (.box 11 53 8192) (.box 11 55 8192)) (.box 7 25 4096) (.box 7 27 4096)),by decide +kernel⟩

private theorem cover21p335 : Certified face21.2 face21.1 3 15 2048 :=
  ⟨(.split (.split (.box 9 57 8192) (.box 9 59 8192) (.box 11 57 8192) (.box 11 59 8192)) (.split (.box 9 61 8192) (.box 9 63 8192) (.box 11 61 8192) (.box 11 63 8192)) (.box 7 29 4096) (.box 7 31 4096)),by decide +kernel⟩

private theorem cover21d327 : Certified face21.2 face21.1 1 7 1024 :=
  merge 1 7 1024 cover21d328 cover21p333 cover21p334 cover21p335

private theorem cover21p336 : Certified face21.2 face21.1 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem cover21p337 : Certified face21.2 face21.1 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem cover21d269 : Certified face21.2 face21.1 1 3 512 :=
  merge 1 3 512 cover21d270 cover21d327 cover21p336 cover21p337

private theorem cover21p338 : Certified face21.2 face21.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover21p339 : Certified face21.2 face21.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover21d267 : Certified face21.2 face21.1 1 1 256 :=
  merge 1 1 256 cover21p268 cover21d269 cover21p338 cover21p339

private theorem cover21p342 : Certified face21.2 face21.1 1 9 1024 :=
  ⟨(.split (.split (.box 1 33 4096) (.box 1 35 4096) (.split (.box 5 65 8192) (.box 5 67 8192) (.box 7 65 8192) (.box 7 67 8192)) (.box 3 35 4096)) (.split (.box 1 37 4096) (.box 1 39 4096) (.box 3 37 4096) (.box 3 39 4096)) (.split (.split (.box 9 65 8192) (.box 9 67 8192) (.box 11 65 8192) (.box 11 67 8192)) (.split (.box 9 69 8192) (.box 9 71 8192) (.box 11 69 8192) (.box 11 71 8192)) (.box 7 33 4096) (.box 7 35 4096)) (.split (.split (.box 9 73 8192) (.box 9 75 8192) (.box 11 73 8192) (.box 11 75 8192)) (.box 5 39 4096) (.box 7 37 4096) (.box 7 39 4096))),by decide +kernel⟩

private theorem cover21p343 : Certified face21.2 face21.1 1 11 1024 :=
  ⟨(.split (.split (.box 1 41 4096) (.box 1 43 4096) (.box 3 41 4096) (.box 3 43 4096)) (.box 1 23 2048) (.split (.box 5 41 4096) (.box 5 43 4096) (.box 7 41 4096) (.box 7 43 4096)) (.split (.box 5 45 4096) (.box 5 47 4096) (.box 7 45 4096) (.box 7 47 4096))),by decide +kernel⟩

private theorem cover21p344 : Certified face21.2 face21.1 3 9 1024 :=
  ⟨(.split (.split (.box 9 33 4096) (.box 9 35 4096) (.box 11 33 4096) (.box 11 35 4096)) (.split (.box 9 37 4096) (.box 9 39 4096) (.box 11 37 4096) (.box 11 39 4096)) (.box 7 17 2048) (.box 7 19 2048)),by decide +kernel⟩

private theorem cover21p345 : Certified face21.2 face21.1 3 11 1024 :=
  ⟨(.split (.split (.box 9 41 4096) (.box 9 43 4096) (.box 11 41 4096) (.box 11 43 4096)) (.split (.box 9 45 4096) (.box 9 47 4096) (.box 11 45 4096) (.box 11 47 4096)) (.box 7 21 2048) (.box 7 23 2048)),by decide +kernel⟩

private theorem cover21d341 : Certified face21.2 face21.1 1 5 512 :=
  merge 1 5 512 cover21p342 cover21p343 cover21p344 cover21p345

private theorem cover21p346 : Certified face21.2 face21.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.split (.box 5 49 4096) (.box 5 51 4096) (.box 7 49 4096) (.box 7 51 4096)) (.split (.box 5 53 4096) (.box 5 55 4096) (.box 7 53 4096) (.box 7 55 4096))) (.split (.box 1 29 2048) (.box 1 31 2048) (.split (.box 5 57 4096) (.box 5 59 4096) (.box 7 57 4096) (.box 7 59 4096)) (.box 3 31 2048)) (.split (.split (.box 9 49 4096) (.box 9 51 4096) (.box 11 49 4096) (.box 11 51 4096)) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover21p347 : Certified face21.2 face21.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover21p348 : Certified face21.2 face21.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover21d340 : Certified face21.2 face21.1 1 3 256 :=
  merge 1 3 256 cover21d341 cover21p346 cover21p347 cover21p348

private theorem cover21p349 : Certified face21.2 face21.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover21p350 : Certified face21.2 face21.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover21d266 : Certified face21.2 face21.1 1 1 128 :=
  merge 1 1 128 cover21d267 cover21d340 cover21p349 cover21p350

private theorem cover21p353 : Certified face21.2 face21.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover21p354 : Certified face21.2 face21.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover21p355 : Certified face21.2 face21.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover21p356 : Certified face21.2 face21.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.split (.box 9 45 2048) (.box 9 47 2048) (.box 11 45 2048) (.box 11 47 2048)) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover21d352 : Certified face21.2 face21.1 1 5 256 :=
  merge 1 5 256 cover21p353 cover21p354 cover21p355 cover21p356

private theorem cover21p358 : Certified face21.2 face21.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover21p359 : Certified face21.2 face21.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover21p360 : Certified face21.2 face21.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover21p361 : Certified face21.2 face21.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover21d357 : Certified face21.2 face21.1 1 7 256 :=
  merge 1 7 256 cover21p358 cover21p359 cover21p360 cover21p361

private theorem cover21p362 : Certified face21.2 face21.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover21p363 : Certified face21.2 face21.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover21d351 : Certified face21.2 face21.1 1 3 128 :=
  merge 1 3 128 cover21d352 cover21d357 cover21p362 cover21p363

private theorem cover21p364 : Certified face21.2 face21.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover21p365 : Certified face21.2 face21.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover21d265 : Certified face21.2 face21.1 1 1 64 :=
  merge 1 1 64 cover21d266 cover21d351 cover21p364 cover21p365

private theorem cover21p366 : Certified face21.2 face21.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover21p367 : Certified face21.2 face21.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover21p368 : Certified face21.2 face21.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover21d264 : Certified face21.2 face21.1 1 1 32 :=
  merge 1 1 32 cover21d265 cover21p366 cover21p367 cover21p368

private theorem cover21p369 : Certified face21.2 face21.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover21p370 : Certified face21.2 face21.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover21p371 : Certified face21.2 face21.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover21d263 : Certified face21.2 face21.1 1 1 16 :=
  merge 1 1 16 cover21d264 cover21p369 cover21p370 cover21p371

private theorem cover21p372 : Certified face21.2 face21.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover21p373 : Certified face21.2 face21.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover21p374 : Certified face21.2 face21.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover21d262 : Certified face21.2 face21.1 1 1 8 :=
  merge 1 1 8 cover21d263 cover21p372 cover21p373 cover21p374

private theorem cover21p375 : Certified face21.2 face21.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover21p376 : Certified face21.2 face21.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover21p377 : Certified face21.2 face21.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover21d261 : Certified face21.2 face21.1 1 1 4 :=
  merge 1 1 4 cover21d262 cover21p375 cover21p376 cover21p377

private theorem cover21p378 : Certified face21.2 face21.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover21p379 : Certified face21.2 face21.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover21p380 : Certified face21.2 face21.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover21d260 : Certified face21.2 face21.1 1 1 2 :=
  merge 1 1 2 cover21d261 cover21p378 cover21p379 cover21p380

private theorem cover21d0 : Certified face21.2 face21.1 0 0 1 :=
  merge 0 0 1 cover21d1 cover21d122 cover21d243 cover21d260

theorem cover21 : Certified face21.2 face21.1 0 0 1 := cover21d0

end Page.Affine.Box
