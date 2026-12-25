module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover18p2 : Certified face18.2 face18.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover18p3 : Certified face18.2 face18.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover18p4 : Certified face18.2 face18.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover18p6 : Certified face18.2 face18.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover18p7 : Certified face18.2 face18.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover18p8 : Certified face18.2 face18.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover18p10 : Certified face18.2 face18.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover18p12 : Certified face18.2 face18.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.box (-15) (-5) 64) (.box (-13) (-7) 64) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover18p13 : Certified face18.2 face18.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover18p14 : Certified face18.2 face18.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover18p16 : Certified face18.2 face18.1 (-11) (-3) 64 :=
  ⟨(.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)),by decide +kernel⟩

private theorem cover18p17 : Certified face18.2 face18.1 (-11) (-1) 64 :=
  ⟨(.split (.split (.box (-47) (-7) 256) (.box (-47) (-5) 256) (.box (-45) (-7) 256) (.box (-45) (-5) 256)) (.box (-23) (-1) 128) (.split (.box (-43) (-7) 256) (.box (-43) (-5) 256) (.box (-41) (-7) 256) (.box (-41) (-5) 256)) (.split (.box (-43) (-3) 256) (.box (-43) (-1) 256) (.box (-41) (-3) 256) (.box (-41) (-1) 256))),by decide +kernel⟩

private theorem cover18p18 : Certified face18.2 face18.1 (-9) (-3) 64 :=
  ⟨(.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))),by decide +kernel⟩

private theorem cover18p19 : Certified face18.2 face18.1 (-9) (-1) 64 :=
  ⟨(.split (.split (.box (-39) (-7) 256) (.box (-39) (-5) 256) (.box (-37) (-7) 256) (.box (-37) (-5) 256)) (.split (.box (-39) (-3) 256) (.box (-39) (-1) 256) (.box (-37) (-3) 256) (.box (-37) (-1) 256)) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.split (.box (-35) (-3) 256) (.box (-35) (-1) 256) (.box (-33) (-3) 256) (.box (-33) (-1) 256))),by decide +kernel⟩

private theorem cover18d15 : Certified face18.2 face18.1 (-5) (-1) 32 :=
  merge (-5) (-1) 32 cover18p16 cover18p17 cover18p18 cover18p19

private theorem cover18d11 : Certified face18.2 face18.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover18p12 cover18p13 cover18p14 cover18d15

private theorem cover18p20 : Certified face18.2 face18.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover18p22 : Certified face18.2 face18.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover18p24 : Certified face18.2 face18.1 (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.box (-13) (-7) 128) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover18p25 : Certified face18.2 face18.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.split (.box (-31) (-3) 256) (.box (-31) (-1) 256) (.split (.box (-59) (-7) 512) (.box (-59) (-5) 512) (.box (-57) (-7) 512) (.box (-57) (-5) 512)) (.box (-29) (-1) 256)) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.split (.box (-55) (-7) 512) (.box (-55) (-5) 512) (.box (-53) (-7) 512) (.box (-53) (-5) 512)) (.box (-27) (-1) 256) (.split (.box (-51) (-7) 512) (.box (-51) (-5) 512) (.box (-49) (-7) 512) (.box (-49) (-5) 512)) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover18p26 : Certified face18.2 face18.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover18p28 : Certified face18.2 face18.1 (-11) (-3) 128 :=
  ⟨(.split (.box (-23) (-7) 256) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.box (-21) (-7) 256) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover18p29 : Certified face18.2 face18.1 (-11) (-1) 128 :=
  ⟨(.split (.split (.box (-47) (-7) 512) (.box (-47) (-5) 512) (.box (-45) (-7) 512) (.box (-45) (-5) 512)) (.split (.box (-47) (-3) 512) (.box (-47) (-1) 512) (.box (-45) (-3) 512) (.box (-45) (-1) 512)) (.split (.box (-43) (-7) 512) (.box (-43) (-5) 512) (.box (-41) (-7) 512) (.box (-41) (-5) 512)) (.split (.box (-43) (-3) 512) (.box (-43) (-1) 512) (.box (-41) (-3) 512) (.box (-41) (-1) 512))),by decide +kernel⟩

private theorem cover18p30 : Certified face18.2 face18.1 (-9) (-3) 128 :=
  ⟨(.split (.box (-19) (-7) 256) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.box (-17) (-7) 256) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem cover18p31 : Certified face18.2 face18.1 (-9) (-1) 128 :=
  ⟨(.split (.split (.box (-39) (-7) 512) (.box (-39) (-5) 512) (.box (-37) (-7) 512) (.box (-37) (-5) 512)) (.split (.box (-39) (-3) 512) (.box (-39) (-1) 512) (.box (-37) (-3) 512) (.box (-37) (-1) 512)) (.split (.box (-35) (-7) 512) (.split (.box (-71) (-11) 1024) (.box (-71) (-9) 1024) (.box (-69) (-11) 1024) (.box (-69) (-9) 1024)) (.box (-33) (-7) 512) (.split (.box (-67) (-11) 1024) (.box (-67) (-9) 1024) (.box (-65) (-11) 1024) (.box (-65) (-9) 1024))) (.split (.split (.box (-71) (-7) 1024) (.box (-71) (-5) 1024) (.box (-69) (-7) 1024) (.box (-69) (-5) 1024)) (.box (-35) (-1) 512) (.split (.box (-67) (-7) 1024) (.box (-67) (-5) 1024) (.box (-65) (-7) 1024) (.box (-65) (-5) 1024)) (.box (-33) (-1) 512))),by decide +kernel⟩

private theorem cover18d27 : Certified face18.2 face18.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover18p28 cover18p29 cover18p30 cover18p31

private theorem cover18d23 : Certified face18.2 face18.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover18p24 cover18p25 cover18p26 cover18d27

private theorem cover18p32 : Certified face18.2 face18.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover18p34 : Certified face18.2 face18.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover18p36 : Certified face18.2 face18.1 (-7) (-3) 128 :=
  ⟨(.split (.box (-15) (-7) 256) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.box (-13) (-7) 256) (.split (.box (-27) (-11) 512) (.box (-27) (-9) 512) (.box (-25) (-11) 512) (.box (-25) (-9) 512))),by decide +kernel⟩

private theorem cover18p38 : Certified face18.2 face18.1 (-15) (-3) 256 :=
  ⟨(.split (.box (-31) (-7) 512) (.split (.box (-63) (-11) 1024) (.box (-63) (-9) 1024) (.box (-61) (-11) 1024) (.box (-61) (-9) 1024)) (.box (-29) (-7) 512) (.split (.box (-59) (-11) 1024) (.box (-59) (-9) 1024) (.box (-57) (-11) 1024) (.box (-57) (-9) 1024))),by decide +kernel⟩

private theorem cover18p39 : Certified face18.2 face18.1 (-15) (-1) 256 :=
  ⟨(.split (.split (.box (-63) (-7) 1024) (.box (-63) (-5) 1024) (.box (-61) (-7) 1024) (.box (-61) (-5) 1024)) (.split (.box (-63) (-3) 1024) (.box (-63) (-1) 1024) (.box (-61) (-3) 1024) (.box (-61) (-1) 1024)) (.split (.box (-59) (-7) 1024) (.box (-59) (-5) 1024) (.box (-57) (-7) 1024) (.split (.box (-115) (-11) 2048) (.box (-115) (-9) 2048) (.box (-113) (-11) 2048) (.box (-113) (-9) 2048))) (.split (.box (-59) (-3) 1024) (.box (-59) (-1) 1024) (.box (-57) (-3) 1024) (.box (-57) (-1) 1024))),by decide +kernel⟩

private theorem cover18p40 : Certified face18.2 face18.1 (-13) (-3) 256 :=
  ⟨(.split (.box (-27) (-7) 512) (.split (.box (-55) (-11) 1024) (.box (-55) (-9) 1024) (.box (-53) (-11) 1024) (.box (-53) (-9) 1024)) (.box (-25) (-7) 512) (.split (.box (-51) (-11) 1024) (.box (-51) (-9) 1024) (.box (-49) (-11) 1024) (.box (-49) (-9) 1024))),by decide +kernel⟩

private theorem cover18p42 : Certified face18.2 face18.1 (-27) (-3) 512 :=
  ⟨(.split (.split (.box (-111) (-15) 2048) (.box (-111) (-13) 2048) (.box (-109) (-15) 2048) (.box (-109) (-13) 2048)) (.split (.box (-111) (-11) 2048) (.box (-111) (-9) 2048) (.box (-109) (-11) 2048) (.box (-109) (-9) 2048)) (.split (.box (-107) (-15) 2048) (.box (-107) (-13) 2048) (.box (-105) (-15) 2048) (.box (-105) (-13) 2048)) (.split (.split (.box (-215) (-23) 4096) (.box (-215) (-21) 4096) (.box (-213) (-23) 4096) (.box (-213) (-21) 4096)) (.box (-107) (-9) 2048) (.split (.box (-211) (-23) 4096) (.box (-211) (-21) 4096) (.box (-209) (-23) 4096) (.box (-209) (-21) 4096)) (.split (.box (-211) (-19) 4096) (.box (-211) (-17) 4096) (.box (-209) (-19) 4096) (.box (-209) (-17) 4096)))),by decide +kernel⟩

private theorem cover18p43 : Certified face18.2 face18.1 (-27) (-1) 512 :=
  ⟨(.split (.split (.box (-111) (-7) 2048) (.box (-111) (-5) 2048) (.box (-109) (-7) 2048) (.box (-109) (-5) 2048)) (.box (-55) (-1) 1024) (.split (.box (-107) (-7) 2048) (.box (-107) (-5) 2048) (.box (-105) (-7) 2048) (.box (-105) (-5) 2048)) (.box (-53) (-1) 1024)),by decide +kernel⟩

private theorem cover18p45 : Certified face18.2 face18.1 (-51) (-7) 1024 :=
  ⟨(.split (.box (-103) (-15) 2048) (.box (-103) (-13) 2048) (.box (-101) (-15) 2048) (.box (-101) (-13) 2048)),by decide +kernel⟩

private theorem cover18p47 : Certified face18.2 face18.1 (-103) (-11) 2048 :=
  ⟨(.split (.box (-207) (-23) 4096) (.box (-207) (-21) 4096) (.box (-205) (-23) 4096) (.box (-205) (-21) 4096)),by decide +kernel⟩

private theorem cover18p48 : Certified face18.2 face18.1 (-103) (-9) 2048 :=
  ⟨(.split (.split (.box (-415) (-39) 8192) (.box (-415) (-37) 8192) (.box (-413) (-39) 8192) (.box (-413) (-37) 8192)) (.split (.box (-415) (-35) 8192) (.box (-415) (-33) 8192) (.box (-413) (-35) 8192) (.box (-413) (-33) 8192)) (.split (.box (-411) (-39) 8192) (.box (-411) (-37) 8192) (.box (-409) (-39) 8192) (.box (-409) (-37) 8192)) (.split (.box (-411) (-35) 8192) (.box (-411) (-33) 8192) (.box (-409) (-35) 8192) (.box (-409) (-33) 8192))),by decide +kernel⟩

private theorem cover18p49 : Certified face18.2 face18.1 (-101) (-11) 2048 :=
  ⟨(.split (.box (-203) (-23) 4096) (.box (-203) (-21) 4096) (.box (-201) (-23) 4096) (.box (-201) (-21) 4096)),by decide +kernel⟩

private theorem cover18p51 : Certified face18.2 face18.1 (-203) (-19) 4096 :=
  ⟨(.split (.box (-407) (-39) 8192) (.split (.box (-815) (-75) 16384) (.box (-815) (-73) 16384) (.box (-813) (-75) 16384) (.box (-813) (-73) 16384)) (.box (-405) (-39) 8192) (.split (.box (-811) (-75) 16384) (.box (-811) (-73) 16384) (.box (-809) (-75) 16384) (.box (-809) (-73) 16384))),by decide +kernel⟩

private theorem cover18p52 : Certified face18.2 face18.1 (-203) (-17) 4096 :=
  ⟨(.split (.split (.box (-815) (-71) 16384) (.box (-815) (-69) 16384) (.box (-813) (-71) 16384) (.box (-813) (-69) 16384)) (.box (-407) (-33) 8192) (.split (.box (-811) (-71) 16384) (.box (-811) (-69) 16384) (.box (-809) (-71) 16384) (.box (-809) (-69) 16384)) (.box (-405) (-33) 8192)),by decide +kernel⟩

private theorem cover18p53 : Certified face18.2 face18.1 (-201) (-19) 4096 :=
  ⟨(.split (.box (-403) (-39) 8192) (.split (.box (-807) (-75) 16384) (.box (-807) (-73) 16384) (.box (-805) (-75) 16384) (.split (.box (-1611) (-147) 32768) (.box (-1611) (-145) 32768) (.box (-1609) (-147) 32768) (.box (-1609) (-145) 32768))) (.box (-401) (-39) 8192) (.split (.box (-803) (-75) 16384) (.split (.box (-1607) (-147) 32768) (.box (-1607) (-145) 32768) (.box (-1605) (-147) 32768) (.box (-1605) (-145) 32768)) (.box (-801) (-75) 16384) (.split (.box (-1603) (-147) 32768) (.box (-1603) (-145) 32768) (.box (-1601) (-147) 32768) (.box (-1601) (-145) 32768)))),by decide +kernel⟩

private theorem cover18p54 : Certified face18.2 face18.1 (-201) (-17) 4096 :=
  ⟨(.split (.split (.box (-807) (-71) 16384) (.box (-807) (-69) 16384) (.split (.box (-1611) (-143) 32768) (.box (-1611) (-141) 32768) (.box (-1609) (-143) 32768) (.box (-1609) (-141) 32768)) (.box (-805) (-69) 16384)) (.box (-403) (-33) 8192) (.split (.split (.box (-1607) (-143) 32768) (.box (-1607) (-141) 32768) (.box (-1605) (-143) 32768) (.box (-1605) (-141) 32768)) (.box (-803) (-69) 16384) (.split (.box (-1603) (-143) 32768) (.box (-1603) (-141) 32768) (.box (-1601) (-143) 32768) (.box (-1601) (-141) 32768)) (.box (-801) (-69) 16384)) (.box (-401) (-33) 8192)),by decide +kernel⟩

private theorem cover18d50 : Certified face18.2 face18.1 (-101) (-9) 2048 :=
  merge (-101) (-9) 2048 cover18p51 cover18p52 cover18p53 cover18p54

private theorem cover18d46 : Certified face18.2 face18.1 (-51) (-5) 1024 :=
  merge (-51) (-5) 1024 cover18p47 cover18p48 cover18p49 cover18d50

private theorem cover18p55 : Certified face18.2 face18.1 (-49) (-7) 1024 :=
  ⟨(.split (.box (-99) (-15) 2048) (.box (-99) (-13) 2048) (.box (-97) (-15) 2048) (.box (-97) (-13) 2048)),by decide +kernel⟩

private theorem cover18p57 : Certified face18.2 face18.1 (-99) (-11) 2048 :=
  ⟨(.split (.box (-199) (-23) 4096) (.box (-199) (-21) 4096) (.box (-197) (-23) 4096) (.box (-197) (-21) 4096)),by decide +kernel⟩

private theorem cover18p59 : Certified face18.2 face18.1 (-199) (-19) 4096 :=
  ⟨(.split (.box (-399) (-39) 8192) (.split (.box (-799) (-75) 16384) (.split (.box (-1599) (-147) 32768) (.box (-1599) (-145) 32768) (.box (-1597) (-147) 32768) (.box (-1597) (-145) 32768)) (.box (-797) (-75) 16384) (.split (.box (-1595) (-147) 32768) (.box (-1595) (-145) 32768) (.box (-1593) (-147) 32768) (.box (-1593) (-145) 32768))) (.box (-397) (-39) 8192) (.split (.box (-795) (-75) 16384) (.split (.box (-1591) (-147) 32768) (.box (-1591) (-145) 32768) (.box (-1589) (-147) 32768) (.box (-1589) (-145) 32768)) (.box (-793) (-75) 16384) (.split (.box (-1587) (-147) 32768) (.box (-1587) (-145) 32768) (.box (-1585) (-147) 32768) (.box (-1585) (-145) 32768)))),by decide +kernel⟩

private theorem cover18p60 : Certified face18.2 face18.1 (-199) (-17) 4096 :=
  ⟨(.split (.split (.split (.box (-1599) (-143) 32768) (.box (-1599) (-141) 32768) (.box (-1597) (-143) 32768) (.box (-1597) (-141) 32768)) (.box (-799) (-69) 16384) (.split (.box (-1595) (-143) 32768) (.box (-1595) (-141) 32768) (.box (-1593) (-143) 32768) (.box (-1593) (-141) 32768)) (.box (-797) (-69) 16384)) (.box (-399) (-33) 8192) (.split (.split (.box (-1591) (-143) 32768) (.box (-1591) (-141) 32768) (.box (-1589) (-143) 32768) (.box (-1589) (-141) 32768)) (.box (-795) (-69) 16384) (.split (.box (-1587) (-143) 32768) (.box (-1587) (-141) 32768) (.box (-1585) (-143) 32768) (.box (-1585) (-141) 32768)) (.box (-793) (-69) 16384)) (.box (-397) (-33) 8192)),by decide +kernel⟩

private theorem cover18p61 : Certified face18.2 face18.1 (-197) (-19) 4096 :=
  ⟨(.split (.box (-395) (-39) 8192) (.split (.box (-791) (-75) 16384) (.box (-791) (-73) 16384) (.box (-789) (-75) 16384) (.box (-789) (-73) 16384)) (.box (-393) (-39) 8192) (.split (.box (-787) (-75) 16384) (.box (-787) (-73) 16384) (.box (-785) (-75) 16384) (.box (-785) (-73) 16384))),by decide +kernel⟩

private theorem cover18p62 : Certified face18.2 face18.1 (-197) (-17) 4096 :=
  ⟨(.split (.split (.box (-791) (-71) 16384) (.box (-791) (-69) 16384) (.box (-789) (-71) 16384) (.box (-789) (-69) 16384)) (.box (-395) (-33) 8192) (.split (.box (-787) (-71) 16384) (.box (-787) (-69) 16384) (.box (-785) (-71) 16384) (.box (-785) (-69) 16384)) (.box (-393) (-33) 8192)),by decide +kernel⟩

private theorem cover18d58 : Certified face18.2 face18.1 (-99) (-9) 2048 :=
  merge (-99) (-9) 2048 cover18p59 cover18p60 cover18p61 cover18p62

private theorem cover18p63 : Certified face18.2 face18.1 (-97) (-11) 2048 :=
  ⟨(.split (.box (-195) (-23) 4096) (.box (-195) (-21) 4096) (.box (-193) (-23) 4096) (.box (-193) (-21) 4096)),by decide +kernel⟩

private theorem cover18p64 : Certified face18.2 face18.1 (-97) (-9) 2048 :=
  ⟨(.split (.split (.box (-391) (-39) 8192) (.box (-391) (-37) 8192) (.box (-389) (-39) 8192) (.box (-389) (-37) 8192)) (.split (.box (-391) (-35) 8192) (.box (-391) (-33) 8192) (.box (-389) (-35) 8192) (.box (-389) (-33) 8192)) (.split (.box (-387) (-39) 8192) (.box (-387) (-37) 8192) (.box (-385) (-39) 8192) (.box (-385) (-37) 8192)) (.split (.box (-387) (-35) 8192) (.box (-387) (-33) 8192) (.box (-385) (-35) 8192) (.box (-385) (-33) 8192))),by decide +kernel⟩

private theorem cover18d56 : Certified face18.2 face18.1 (-49) (-5) 1024 :=
  merge (-49) (-5) 1024 cover18p57 cover18d58 cover18p63 cover18p64

private theorem cover18d44 : Certified face18.2 face18.1 (-25) (-3) 512 :=
  merge (-25) (-3) 512 cover18p45 cover18d46 cover18p55 cover18d56

private theorem cover18p65 : Certified face18.2 face18.1 (-25) (-1) 512 :=
  ⟨(.split (.split (.box (-103) (-7) 2048) (.box (-103) (-5) 2048) (.box (-101) (-7) 2048) (.box (-101) (-5) 2048)) (.box (-51) (-1) 1024) (.split (.split (.box (-199) (-15) 4096) (.box (-199) (-13) 4096) (.box (-197) (-15) 4096) (.box (-197) (-13) 4096)) (.box (-99) (-5) 2048) (.split (.box (-195) (-15) 4096) (.box (-195) (-13) 4096) (.box (-193) (-15) 4096) (.box (-193) (-13) 4096)) (.box (-97) (-5) 2048)) (.box (-49) (-1) 1024)),by decide +kernel⟩

private theorem cover18d41 : Certified face18.2 face18.1 (-13) (-1) 256 :=
  merge (-13) (-1) 256 cover18p42 cover18p43 cover18d44 cover18p65

private theorem cover18d37 : Certified face18.2 face18.1 (-7) (-1) 128 :=
  merge (-7) (-1) 128 cover18p38 cover18p39 cover18p40 cover18d41

private theorem cover18p66 : Certified face18.2 face18.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.box (-23) (-9) 512) (.box (-21) (-11) 512) (.box (-21) (-9) 512)) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover18p68 : Certified face18.2 face18.1 (-11) (-3) 256 :=
  ⟨(.split (.box (-23) (-7) 512) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.box (-21) (-7) 512) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.box (-41) (-11) 1024) (.box (-41) (-9) 1024))),by decide +kernel⟩

private theorem cover18p70 : Certified face18.2 face18.1 (-23) (-3) 512 :=
  ⟨(.split (.box (-47) (-7) 1024) (.split (.box (-95) (-11) 2048) (.split (.box (-191) (-19) 4096) (.box (-191) (-17) 4096) (.box (-189) (-19) 4096) (.box (-189) (-17) 4096)) (.box (-93) (-11) 2048) (.box (-93) (-9) 2048)) (.box (-45) (-7) 1024) (.split (.box (-91) (-11) 2048) (.box (-91) (-9) 2048) (.box (-89) (-11) 2048) (.box (-89) (-9) 2048))),by decide +kernel⟩

private theorem cover18p71 : Certified face18.2 face18.1 (-23) (-1) 512 :=
  ⟨(.split (.split (.box (-95) (-7) 2048) (.box (-95) (-5) 2048) (.box (-93) (-7) 2048) (.box (-93) (-5) 2048)) (.box (-47) (-1) 1024) (.split (.box (-91) (-7) 2048) (.box (-91) (-5) 2048) (.box (-89) (-7) 2048) (.box (-89) (-5) 2048)) (.box (-45) (-1) 1024)),by decide +kernel⟩

private theorem cover18p72 : Certified face18.2 face18.1 (-21) (-3) 512 :=
  ⟨(.split (.box (-43) (-7) 1024) (.split (.box (-87) (-11) 2048) (.box (-87) (-9) 2048) (.box (-85) (-11) 2048) (.box (-85) (-9) 2048)) (.box (-41) (-7) 1024) (.split (.box (-83) (-11) 2048) (.box (-83) (-9) 2048) (.box (-81) (-11) 2048) (.box (-81) (-9) 2048))),by decide +kernel⟩

private theorem cover18p73 : Certified face18.2 face18.1 (-21) (-1) 512 :=
  ⟨(.split (.box (-43) (-3) 1024) (.box (-43) (-1) 1024) (.box (-41) (-3) 1024) (.box (-41) (-1) 1024)),by decide +kernel⟩

private theorem cover18d69 : Certified face18.2 face18.1 (-11) (-1) 256 :=
  merge (-11) (-1) 256 cover18p70 cover18p71 cover18p72 cover18p73

private theorem cover18p74 : Certified face18.2 face18.1 (-9) (-3) 256 :=
  ⟨(.split (.box (-19) (-7) 512) (.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.box (-37) (-11) 1024) (.box (-37) (-9) 1024)) (.box (-17) (-7) 512) (.split (.box (-35) (-11) 1024) (.box (-35) (-9) 1024) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))),by decide +kernel⟩

private theorem cover18p75 : Certified face18.2 face18.1 (-9) (-1) 256 :=
  ⟨(.split (.split (.box (-39) (-7) 1024) (.box (-39) (-5) 1024) (.box (-37) (-7) 1024) (.box (-37) (-5) 1024)) (.box (-19) (-1) 512) (.split (.box (-35) (-7) 1024) (.box (-35) (-5) 1024) (.box (-33) (-7) 1024) (.box (-33) (-5) 1024)) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover18d67 : Certified face18.2 face18.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover18p68 cover18d69 cover18p74 cover18p75

private theorem cover18d35 : Certified face18.2 face18.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover18p36 cover18d37 cover18p66 cover18d67

private theorem cover18p76 : Certified face18.2 face18.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover18p78 : Certified face18.2 face18.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover18p80 : Certified face18.2 face18.1 (-7) (-3) 256 :=
  ⟨(.split (.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.box (-25) (-11) 1024) (.box (-25) (-9) 1024))),by decide +kernel⟩

private theorem cover18p81 : Certified face18.2 face18.1 (-7) (-1) 256 :=
  ⟨(.split (.split (.box (-31) (-7) 1024) (.box (-31) (-5) 1024) (.box (-29) (-7) 1024) (.box (-29) (-5) 1024)) (.box (-15) (-1) 512) (.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.box (-25) (-7) 1024) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover18p82 : Certified face18.2 face18.1 (-5) (-3) 256 :=
  ⟨(.split (.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)) (.split (.box (-23) (-11) 1024) (.box (-23) (-9) 1024) (.box (-21) (-11) 1024) (.box (-21) (-9) 1024)) (.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)) (.split (.box (-19) (-11) 1024) (.box (-19) (-9) 1024) (.box (-17) (-11) 1024) (.box (-17) (-9) 1024))),by decide +kernel⟩

private theorem cover18p83 : Certified face18.2 face18.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.box (-17) (-7) 1024) (.box (-17) (-5) 1024)) (.box (-9) (-1) 512)),by decide +kernel⟩

private theorem cover18d79 : Certified face18.2 face18.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover18p80 cover18p81 cover18p82 cover18p83

private theorem cover18p84 : Certified face18.2 face18.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover18p86 : Certified face18.2 face18.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.box (-15) (-9) 1024) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover18p87 : Certified face18.2 face18.1 (-3) (-1) 256 :=
  ⟨(.split (.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)) (.box (-7) (-1) 512) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem cover18p88 : Certified face18.2 face18.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover18p90 : Certified face18.2 face18.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.box (-5) (-5) 1024)),by decide +kernel⟩

private theorem cover18p91 : Certified face18.2 face18.1 (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.box (-19) (-9) 4096) (.box (-17) (-11) 4096) (.box (-17) (-9) 4096))) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.split (.box (-19) (-7) 4096) (.box (-19) (-5) 4096) (.box (-17) (-7) 4096) (.box (-17) (-5) 4096)) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover18p92 : Certified face18.2 face18.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.box (-3) (-5) 1024) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover18p94 : Certified face18.2 face18.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.split (.box (-31) (-19) 8192) (.box (-31) (-17) 8192) (.box (-29) (-19) 8192) (.box (-29) (-17) 8192)) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover18p96 : Certified face18.2 face18.1 (-7) (-3) 2048 :=
  ⟨(.split (.split (.box (-31) (-15) 8192) (.box (-31) (-13) 8192) (.box (-29) (-15) 8192) (.box (-29) (-13) 8192)) (.box (-15) (-5) 4096) (.split (.split (.box (-55) (-31) 16384) (.box (-55) (-29) 16384) (.box (-53) (-31) 16384) (.box (-53) (-29) 16384)) (.box (-27) (-13) 8192) (.box (-25) (-15) 8192) (.split (.box (-51) (-27) 16384) (.box (-51) (-25) 16384) (.box (-49) (-27) 16384) (.box (-49) (-25) 16384))) (.split (.box (-27) (-11) 8192) (.box (-27) (-9) 8192) (.box (-25) (-11) 8192) (.box (-25) (-9) 8192))),by decide +kernel⟩

private theorem cover18p97 : Certified face18.2 face18.1 (-7) (-1) 2048 :=
  ⟨(.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)),by decide +kernel⟩

private theorem cover18p98 : Certified face18.2 face18.1 (-5) (-3) 2048 :=
  ⟨(.split (.split (.box (-23) (-15) 8192) (.box (-23) (-13) 8192) (.box (-21) (-15) 8192) (.box (-21) (-13) 8192)) (.split (.split (.box (-47) (-23) 16384) (.box (-47) (-21) 16384) (.box (-45) (-23) 16384) (.box (-45) (-21) 16384)) (.split (.box (-47) (-19) 16384) (.box (-47) (-17) 16384) (.box (-45) (-19) 16384) (.box (-45) (-17) 16384)) (.box (-21) (-11) 8192) (.split (.box (-43) (-19) 16384) (.box (-43) (-17) 16384) (.box (-41) (-19) 16384) (.box (-41) (-17) 16384))) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)),by decide +kernel⟩

private theorem cover18p99 : Certified face18.2 face18.1 (-5) (-1) 2048 :=
  ⟨(.split (.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.split (.box (-43) (-15) 16384) (.box (-43) (-13) 16384) (.box (-41) (-15) 16384) (.box (-41) (-13) 16384)) (.box (-21) (-5) 8192)) (.split (.box (-23) (-3) 8192) (.box (-23) (-1) 8192) (.box (-21) (-3) 8192) (.box (-21) (-1) 8192)) (.split (.box (-19) (-7) 8192) (.split (.box (-39) (-11) 16384) (.box (-39) (-9) 16384) (.box (-37) (-11) 16384) (.box (-37) (-9) 16384)) (.box (-17) (-7) 8192) (.box (-17) (-5) 8192)) (.split (.split (.box (-39) (-7) 16384) (.box (-39) (-5) 16384) (.box (-37) (-7) 16384) (.box (-37) (-5) 16384)) (.box (-19) (-1) 8192) (.split (.box (-35) (-7) 16384) (.box (-35) (-5) 16384) (.box (-33) (-7) 16384) (.box (-33) (-5) 16384)) (.split (.box (-35) (-3) 16384) (.box (-35) (-1) 16384) (.box (-33) (-3) 16384) (.box (-33) (-1) 16384)))),by decide +kernel⟩

private theorem cover18d95 : Certified face18.2 face18.1 (-3) (-1) 1024 :=
  merge (-3) (-1) 1024 cover18p96 cover18p97 cover18p98 cover18p99

private theorem cover18p100 : Certified face18.2 face18.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover18p101 : Certified face18.2 face18.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.split (.box (-15) (-3) 8192) (.box (-15) (-1) 8192) (.box (-13) (-3) 8192) (.box (-13) (-1) 8192)) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover18d93 : Certified face18.2 face18.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover18p94 cover18d95 cover18p100 cover18p101

private theorem cover18d89 : Certified face18.2 face18.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover18p90 cover18p91 cover18p92 cover18d93

private theorem cover18d85 : Certified face18.2 face18.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover18p86 cover18p87 cover18p88 cover18d89

private theorem cover18d77 : Certified face18.2 face18.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover18p78 cover18d79 cover18p84 cover18d85

private theorem cover18d33 : Certified face18.2 face18.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover18p34 cover18d35 cover18p76 cover18d77

private theorem cover18d21 : Certified face18.2 face18.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover18p22 cover18d23 cover18p32 cover18d33

private theorem cover18d9 : Certified face18.2 face18.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover18p10 cover18d11 cover18p20 cover18d21

private theorem cover18d5 : Certified face18.2 face18.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover18p6 cover18p7 cover18p8 cover18d9

private theorem cover18d1 : Certified face18.2 face18.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover18p2 cover18p3 cover18p4 cover18d5

private theorem cover18p103 : Certified face18.2 face18.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover18p104 : Certified face18.2 face18.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover18p106 : Certified face18.2 face18.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.box (-5) 1 16) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover18p107 : Certified face18.2 face18.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover18p109 : Certified face18.2 face18.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover18p110 : Certified face18.2 face18.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover18p112 : Certified face18.2 face18.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.split (.box (-27) 1 256) (.box (-27) 3 256) (.box (-25) 1 256) (.box (-25) 3 256)) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover18p113 : Certified face18.2 face18.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover18p116 : Certified face18.2 face18.1 (-7) 1 128 :=
  ⟨(.split (.box (-15) 1 256) (.box (-15) 3 256) (.split (.box (-27) 1 512) (.box (-27) 3 512) (.box (-25) 1 512) (.box (-25) 3 512)) (.box (-13) 3 256)),by decide +kernel⟩

private theorem cover18p117 : Certified face18.2 face18.1 (-7) 3 128 :=
  ⟨(.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)),by decide +kernel⟩

private theorem cover18p118 : Certified face18.2 face18.1 (-5) 1 128 :=
  ⟨(.split (.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)) (.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.split (.box (-35) 5 1024) (.box (-35) 7 1024) (.box (-33) 5 1024) (.box (-33) 7 1024))) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))),by decide +kernel⟩

private theorem cover18p119 : Certified face18.2 face18.1 (-5) 3 128 :=
  ⟨(.split (.split (.box (-23) 9 512) (.box (-23) 11 512) (.box (-21) 9 512) (.box (-21) 11 512)) (.split (.box (-23) 13 512) (.box (-23) 15 512) (.box (-21) 13 512) (.box (-21) 15 512)) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.split (.box (-19) 13 512) (.box (-19) 15 512) (.box (-17) 13 512) (.box (-17) 15 512))),by decide +kernel⟩

private theorem cover18d115 : Certified face18.2 face18.1 (-3) 1 64 :=
  merge (-3) 1 64 cover18p116 cover18p117 cover18p118 cover18p119

private theorem cover18p120 : Certified face18.2 face18.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover18p123 : Certified face18.2 face18.1 (-7) 1 256 :=
  ⟨(.split (.split (.box (-31) 1 1024) (.box (-31) 3 1024) (.box (-29) 1 1024) (.box (-29) 3 1024)) (.split (.box (-31) 5 1024) (.box (-31) 7 1024) (.box (-29) 5 1024) (.box (-29) 7 1024)) (.split (.box (-27) 1 1024) (.box (-27) 3 1024) (.box (-25) 1 1024) (.box (-25) 3 1024)) (.split (.box (-27) 5 1024) (.box (-27) 7 1024) (.split (.box (-51) 9 2048) (.box (-51) 11 2048) (.split (.box (-99) 17 4096) (.box (-99) 19 4096) (.box (-97) 17 4096) (.box (-97) 19 4096)) (.split (.box (-99) 21 4096) (.box (-99) 23 4096) (.box (-97) 21 4096) (.box (-97) 23 4096))) (.split (.box (-51) 13 2048) (.box (-51) 15 2048) (.split (.box (-99) 25 4096) (.box (-99) 27 4096) (.box (-97) 25 4096) (.box (-97) 27 4096)) (.box (-49) 15 2048)))),by decide +kernel⟩

private theorem cover18p124 : Certified face18.2 face18.1 (-7) 3 256 :=
  ⟨(.split (.box (-15) 5 512) (.box (-15) 7 512) (.split (.box (-27) 9 1024) (.box (-27) 11 1024) (.box (-25) 9 1024) (.box (-25) 11 1024)) (.box (-13) 7 512)),by decide +kernel⟩

private theorem cover18p126 : Certified face18.2 face18.1 (-11) 1 512 :=
  ⟨(.split (.box (-23) 1 1024) (.box (-23) 3 1024) (.box (-21) 1 1024) (.box (-21) 3 1024)),by decide +kernel⟩

private theorem cover18p129 : Certified face18.2 face18.1 (-47) 9 2048 :=
  ⟨(.split (.box (-95) 17 4096) (.box (-95) 19 4096) (.box (-93) 17 4096) (.box (-93) 19 4096)),by decide +kernel⟩

private theorem cover18p131 : Certified face18.2 face18.1 (-95) 21 4096 :=
  ⟨(.split (.box (-191) 41 8192) (.box (-191) 43 8192) (.box (-189) 41 8192) (.split (.box (-379) 85 16384) (.box (-379) 87 16384) (.box (-377) 85 16384) (.split (.box (-755) 173 32768) (.box (-755) 175 32768) (.box (-753) 173 32768) (.box (-753) 175 32768)))),by decide +kernel⟩

private theorem cover18p132 : Certified face18.2 face18.1 (-95) 23 4096 :=
  ⟨(.split (.box (-191) 45 8192) (.box (-191) 47 8192) (.split (.box (-379) 89 16384) (.box (-379) 91 16384) (.split (.box (-755) 177 32768) (.box (-755) 179 32768) (.box (-753) 177 32768) (.box (-753) 179 32768)) (.box (-377) 91 16384)) (.box (-189) 47 8192)),by decide +kernel⟩

private theorem cover18p133 : Certified face18.2 face18.1 (-93) 21 4096 :=
  ⟨(.split (.box (-187) 41 8192) (.split (.box (-375) 85 16384) (.split (.box (-751) 173 32768) (.box (-751) 175 32768) (.box (-749) 173 32768) (.box (-749) 175 32768)) (.box (-373) 85 16384) (.split (.box (-747) 173 32768) (.box (-747) 175 32768) (.box (-745) 173 32768) (.box (-745) 175 32768))) (.box (-185) 41 8192) (.split (.box (-371) 85 16384) (.box (-371) 87 16384) (.box (-369) 85 16384) (.box (-369) 87 16384))),by decide +kernel⟩

private theorem cover18p134 : Certified face18.2 face18.1 (-93) 23 4096 :=
  ⟨(.split (.split (.split (.box (-751) 177 32768) (.box (-751) 179 32768) (.box (-749) 177 32768) (.box (-749) 179 32768)) (.box (-375) 91 16384) (.split (.box (-747) 177 32768) (.box (-747) 179 32768) (.box (-745) 177 32768) (.box (-745) 179 32768)) (.box (-373) 91 16384)) (.box (-187) 47 8192) (.split (.box (-371) 89 16384) (.box (-371) 91 16384) (.box (-369) 89 16384) (.box (-369) 91 16384)) (.box (-185) 47 8192)),by decide +kernel⟩

private theorem cover18d130 : Certified face18.2 face18.1 (-47) 11 2048 :=
  merge (-47) 11 2048 cover18p131 cover18p132 cover18p133 cover18p134

private theorem cover18p135 : Certified face18.2 face18.1 (-45) 9 2048 :=
  ⟨(.box (-45) 9 2048),by decide +kernel⟩

private theorem cover18p136 : Certified face18.2 face18.1 (-45) 11 2048 :=
  ⟨(.split (.split (.box (-183) 41 8192) (.box (-183) 43 8192) (.box (-181) 41 8192) (.box (-181) 43 8192)) (.split (.box (-183) 45 8192) (.box (-183) 47 8192) (.box (-181) 45 8192) (.box (-181) 47 8192)) (.box (-89) 21 4096) (.box (-89) 23 4096)),by decide +kernel⟩

private theorem cover18d128 : Certified face18.2 face18.1 (-23) 5 1024 :=
  merge (-23) 5 1024 cover18p129 cover18d130 cover18p135 cover18p136

private theorem cover18p137 : Certified face18.2 face18.1 (-23) 7 1024 :=
  ⟨(.split (.split (.box (-95) 25 4096) (.box (-95) 27 4096) (.box (-93) 25 4096) (.box (-93) 27 4096)) (.box (-47) 15 2048) (.split (.box (-91) 25 4096) (.box (-91) 27 4096) (.box (-89) 25 4096) (.box (-89) 27 4096)) (.box (-45) 15 2048)),by decide +kernel⟩

private theorem cover18p138 : Certified face18.2 face18.1 (-21) 5 1024 :=
  ⟨(.split (.box (-43) 9 2048) (.box (-43) 11 2048) (.box (-41) 9 2048) (.box (-41) 11 2048)),by decide +kernel⟩

private theorem cover18p139 : Certified face18.2 face18.1 (-21) 7 1024 :=
  ⟨(.split (.box (-43) 13 2048) (.box (-43) 15 2048) (.box (-41) 13 2048) (.box (-41) 15 2048)),by decide +kernel⟩

private theorem cover18d127 : Certified face18.2 face18.1 (-11) 3 512 :=
  merge (-11) 3 512 cover18d128 cover18p137 cover18p138 cover18p139

private theorem cover18p140 : Certified face18.2 face18.1 (-9) 1 512 :=
  ⟨(.box (-9) 1 512),by decide +kernel⟩

private theorem cover18p141 : Certified face18.2 face18.1 (-9) 3 512 :=
  ⟨(.split (.box (-19) 5 1024) (.box (-19) 7 1024) (.box (-17) 5 1024) (.box (-17) 7 1024)),by decide +kernel⟩

private theorem cover18d125 : Certified face18.2 face18.1 (-5) 1 256 :=
  merge (-5) 1 256 cover18p126 cover18d127 cover18p140 cover18p141

private theorem cover18p142 : Certified face18.2 face18.1 (-5) 3 256 :=
  ⟨(.split (.split (.box (-23) 9 1024) (.box (-23) 11 1024) (.box (-21) 9 1024) (.box (-21) 11 1024)) (.box (-11) 7 512) (.split (.box (-19) 9 1024) (.box (-19) 11 1024) (.box (-17) 9 1024) (.box (-17) 11 1024)) (.box (-9) 7 512)),by decide +kernel⟩

private theorem cover18d122 : Certified face18.2 face18.1 (-3) 1 128 :=
  merge (-3) 1 128 cover18p123 cover18p124 cover18d125 cover18p142

private theorem cover18p143 : Certified face18.2 face18.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.box (-5) 7 256)),by decide +kernel⟩

private theorem cover18p145 : Certified face18.2 face18.1 (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.box (-5) 3 512)),by decide +kernel⟩

private theorem cover18p146 : Certified face18.2 face18.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem cover18p148 : Certified face18.2 face18.1 (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem cover18p149 : Certified face18.2 face18.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover18p151 : Certified face18.2 face18.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.split (.box (-19) 1 8192) (.box (-19) 3 8192) (.split (.box (-35) 1 16384) (.box (-35) 3 16384) (.box (-33) 1 16384) (.box (-33) 3 16384)) (.box (-17) 3 8192)) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem cover18p152 : Certified face18.2 face18.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover18p155 : Certified face18.2 face18.1 (-7) 1 4096 :=
  ⟨(.split (.split (.box (-31) 1 16384) (.box (-31) 3 16384) (.box (-29) 1 16384) (.box (-29) 3 16384)) (.split (.box (-31) 5 16384) (.box (-31) 7 16384) (.box (-29) 5 16384) (.box (-29) 7 16384)) (.box (-13) 1 8192) (.split (.box (-27) 5 16384) (.box (-27) 7 16384) (.box (-25) 5 16384) (.box (-25) 7 16384))),by decide +kernel⟩

private theorem cover18p156 : Certified face18.2 face18.1 (-7) 3 4096 :=
  ⟨(.split (.split (.box (-31) 9 16384) (.box (-31) 11 16384) (.box (-29) 9 16384) (.box (-29) 11 16384)) (.box (-15) 7 8192) (.split (.box (-27) 9 16384) (.split (.box (-55) 21 32768) (.box (-55) 23 32768) (.box (-53) 21 32768) (.box (-53) 23 32768)) (.box (-25) 9 16384) (.box (-25) 11 16384)) (.split (.box (-27) 13 16384) (.box (-27) 15 16384) (.split (.box (-51) 25 32768) (.box (-51) 27 32768) (.box (-49) 25 32768) (.box (-49) 27 32768)) (.split (.box (-51) 29 32768) (.box (-51) 31 32768) (.box (-49) 29 32768) (.box (-49) 31 32768)))),by decide +kernel⟩

private theorem cover18p157 : Certified face18.2 face18.1 (-5) 1 4096 :=
  ⟨(.box (-5) 1 4096),by decide +kernel⟩

private theorem cover18p158 : Certified face18.2 face18.1 (-5) 3 4096 :=
  ⟨(.split (.box (-11) 5 8192) (.split (.box (-23) 13 16384) (.box (-23) 15 16384) (.box (-21) 13 16384) (.box (-21) 15 16384)) (.box (-9) 5 8192) (.box (-9) 7 8192)),by decide +kernel⟩

private theorem cover18d154 : Certified face18.2 face18.1 (-3) 1 2048 :=
  merge (-3) 1 2048 cover18p155 cover18p156 cover18p157 cover18p158

private theorem cover18p160 : Certified face18.2 face18.1 (-7) 5 4096 :=
  ⟨(.split (.box (-15) 9 8192) (.box (-15) 11 8192) (.split (.box (-27) 17 16384) (.box (-27) 19 16384) (.box (-25) 17 16384) (.box (-25) 19 16384)) (.box (-13) 11 8192)),by decide +kernel⟩

private theorem cover18p161 : Certified face18.2 face18.1 (-7) 7 4096 :=
  ⟨(.box (-7) 7 4096),by decide +kernel⟩

private theorem cover18p162 : Certified face18.2 face18.1 (-5) 5 4096 :=
  ⟨(.split (.split (.split (.box (-47) 33 32768) (.box (-47) 35 32768) (.box (-45) 33 32768) (.box (-45) 35 32768)) (.split (.box (-47) 37 32768) (.box (-47) 39 32768) (.box (-45) 37 32768) (.box (-45) 39 32768)) (.box (-21) 17 16384) (.split (.box (-43) 37 32768) (.box (-43) 39 32768) (.box (-41) 37 32768) (.box (-41) 39 32768))) (.split (.box (-23) 21 16384) (.box (-23) 23 16384) (.split (.box (-43) 41 32768) (.box (-43) 43 32768) (.box (-41) 41 32768) (.box (-41) 43 32768)) (.split (.box (-43) 45 32768) (.box (-43) 47 32768) (.box (-41) 45 32768) (.box (-41) 47 32768))) (.box (-9) 9 8192) (.split (.box (-19) 21 16384) (.split (.box (-39) 45 32768) (.box (-39) 47 32768) (.box (-37) 45 32768) (.box (-37) 47 32768)) (.box (-17) 21 16384) (.box (-17) 23 16384))),by decide +kernel⟩

private theorem cover18p163 : Certified face18.2 face18.1 (-5) 7 4096 :=
  ⟨(.split (.split (.box (-23) 25 16384) (.box (-23) 27 16384) (.box (-21) 25 16384) (.box (-21) 27 16384)) (.box (-11) 15 8192) (.split (.split (.box (-39) 49 32768) (.box (-39) 51 32768) (.box (-37) 49 32768) (.box (-37) 51 32768)) (.split (.box (-39) 53 32768) (.box (-39) 55 32768) (.box (-37) 53 32768) (.box (-37) 55 32768)) (.box (-17) 25 16384) (.split (.box (-35) 53 32768) (.box (-35) 55 32768) (.box (-33) 53 32768) (.box (-33) 55 32768))) (.split (.box (-19) 29 16384) (.box (-19) 31 16384) (.split (.box (-35) 57 32768) (.box (-35) 59 32768) (.box (-33) 57 32768) (.box (-33) 59 32768)) (.split (.box (-35) 61 32768) (.box (-35) 63 32768) (.box (-33) 61 32768) (.box (-33) 63 32768)))),by decide +kernel⟩

private theorem cover18d159 : Certified face18.2 face18.1 (-3) 3 2048 :=
  merge (-3) 3 2048 cover18p160 cover18p161 cover18p162 cover18p163

private theorem cover18p164 : Certified face18.2 face18.1 (-1) 1 2048 :=
  ⟨(.split (.box (-3) 1 4096) (.box (-3) 3 4096) (.box (-1) 1 4096) (.box (-1) 3 4096)),by decide +kernel⟩

private theorem cover18p165 : Certified face18.2 face18.1 (-1) 3 2048 :=
  ⟨(.split (.box (-3) 5 4096) (.split (.box (-7) 13 8192) (.split (.box (-15) 29 16384) (.box (-15) 31 16384) (.box (-13) 29 16384) (.box (-13) 31 16384)) (.box (-5) 13 8192) (.box (-5) 15 8192)) (.box (-1) 5 4096) (.box (-1) 7 4096)),by decide +kernel⟩

private theorem cover18d153 : Certified face18.2 face18.1 (-1) 1 1024 :=
  merge (-1) 1 1024 cover18d154 cover18d159 cover18p164 cover18p165

private theorem cover18p167 : Certified face18.2 face18.1 (-3) 5 2048 :=
  ⟨(.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.split (.box (-11) 17 8192) (.box (-11) 19 8192) (.split (.box (-19) 33 16384) (.box (-19) 35 16384) (.box (-17) 33 16384) (.box (-17) 35 16384)) (.box (-9) 19 8192)) (.box (-5) 11 4096)),by decide +kernel⟩

private theorem cover18p168 : Certified face18.2 face18.1 (-3) 7 2048 :=
  ⟨(.box (-3) 7 2048),by decide +kernel⟩

private theorem cover18p170 : Certified face18.2 face18.1 (-3) 9 4096 :=
  ⟨(.split (.split (.split (.box (-31) 65 32768) (.box (-31) 67 32768) (.box (-29) 65 32768) (.box (-29) 67 32768)) (.box (-15) 35 16384) (.box (-13) 33 16384) (.box (-13) 35 16384)) (.split (.box (-15) 37 16384) (.box (-15) 39 16384) (.split (.box (-27) 73 32768) (.box (-27) 75 32768) (.box (-25) 73 32768) (.box (-25) 75 32768)) (.box (-13) 39 16384)) (.box (-5) 17 8192) (.split (.box (-11) 37 16384) (.box (-11) 39 16384) (.box (-9) 37 16384) (.box (-9) 39 16384))),by decide +kernel⟩

private theorem cover18p171 : Certified face18.2 face18.1 (-3) 11 4096 :=
  ⟨(.split (.split (.box (-15) 41 16384) (.box (-15) 43 16384) (.box (-13) 41 16384) (.box (-13) 43 16384)) (.box (-7) 23 8192) (.split (.box (-11) 41 16384) (.box (-11) 43 16384) (.box (-9) 41 16384) (.box (-9) 43 16384)) (.split (.box (-11) 45 16384) (.box (-11) 47 16384) (.box (-9) 45 16384) (.box (-9) 47 16384))),by decide +kernel⟩

private theorem cover18p172 : Certified face18.2 face18.1 (-1) 9 4096 :=
  ⟨(.box (-1) 9 4096),by decide +kernel⟩

private theorem cover18p173 : Certified face18.2 face18.1 (-1) 11 4096 :=
  ⟨(.split (.box (-3) 21 8192) (.split (.box (-7) 45 16384) (.box (-7) 47 16384) (.box (-5) 45 16384) (.box (-5) 47 16384)) (.box (-1) 21 8192) (.box (-1) 23 8192)),by decide +kernel⟩

private theorem cover18d169 : Certified face18.2 face18.1 (-1) 5 2048 :=
  merge (-1) 5 2048 cover18p170 cover18p171 cover18p172 cover18p173

private theorem cover18p175 : Certified face18.2 face18.1 (-3) 13 4096 :=
  ⟨(.split (.box (-7) 25 8192) (.box (-7) 27 8192) (.split (.box (-11) 49 16384) (.box (-11) 51 16384) (.box (-9) 49 16384) (.box (-9) 51 16384)) (.split (.box (-11) 53 16384) (.box (-11) 55 16384) (.box (-9) 53 16384) (.box (-9) 55 16384))),by decide +kernel⟩

private theorem cover18p176 : Certified face18.2 face18.1 (-3) 15 4096 :=
  ⟨(.split (.box (-7) 29 8192) (.box (-7) 31 8192) (.box (-5) 29 8192) (.box (-5) 31 8192)),by decide +kernel⟩

private theorem cover18p177 : Certified face18.2 face18.1 (-1) 13 4096 :=
  ⟨(.split (.split (.box (-7) 49 16384) (.box (-7) 51 16384) (.box (-5) 49 16384) (.box (-5) 51 16384)) (.split (.box (-7) 53 16384) (.box (-7) 55 16384) (.box (-5) 53 16384) (.box (-5) 55 16384)) (.box (-1) 25 8192) (.split (.box (-3) 53 16384) (.box (-3) 55 16384) (.box (-1) 53 16384) (.box (-1) 55 16384))),by decide +kernel⟩

private theorem cover18p178 : Certified face18.2 face18.1 (-1) 15 4096 :=
  ⟨(.split (.split (.box (-7) 57 16384) (.box (-7) 59 16384) (.box (-5) 57 16384) (.box (-5) 59 16384)) (.split (.box (-7) 61 16384) (.box (-7) 63 16384) (.box (-5) 61 16384) (.box (-5) 63 16384)) (.split (.box (-3) 57 16384) (.box (-3) 59 16384) (.box (-1) 57 16384) (.box (-1) 59 16384)) (.split (.split (.box (-7) 121 32768) (.box (-7) 123 32768) (.box (-5) 121 32768) (.box (-5) 123 32768)) (.split (.box (-7) 125 32768) (.box (-7) 127 32768) (.box (-5) 125 32768) (.box (-5) 127 32768)) (.box (-1) 61 16384) (.box (-1) 63 16384))),by decide +kernel⟩

private theorem cover18d174 : Certified face18.2 face18.1 (-1) 7 2048 :=
  merge (-1) 7 2048 cover18p175 cover18p176 cover18p177 cover18p178

private theorem cover18d166 : Certified face18.2 face18.1 (-1) 3 1024 :=
  merge (-1) 3 1024 cover18p167 cover18p168 cover18d169 cover18d174

private theorem cover18d150 : Certified face18.2 face18.1 (-1) 1 512 :=
  merge (-1) 1 512 cover18p151 cover18p152 cover18d153 cover18d166

private theorem cover18p180 : Certified face18.2 face18.1 (-3) 5 1024 :=
  ⟨(.box (-3) 5 1024),by decide +kernel⟩

private theorem cover18p181 : Certified face18.2 face18.1 (-3) 7 1024 :=
  ⟨(.box (-3) 7 1024),by decide +kernel⟩

private theorem cover18p183 : Certified face18.2 face18.1 (-3) 9 2048 :=
  ⟨(.box (-3) 9 2048),by decide +kernel⟩

private theorem cover18p184 : Certified face18.2 face18.1 (-3) 11 2048 :=
  ⟨(.box (-3) 11 2048),by decide +kernel⟩

private theorem cover18p186 : Certified face18.2 face18.1 (-3) 17 4096 :=
  ⟨(.box (-3) 17 4096),by decide +kernel⟩

private theorem cover18p187 : Certified face18.2 face18.1 (-3) 19 4096 :=
  ⟨(.box (-3) 19 4096),by decide +kernel⟩

private theorem cover18p188 : Certified face18.2 face18.1 (-1) 17 4096 :=
  ⟨(.split (.box (-3) 33 8192) (.box (-3) 35 8192) (.split (.split (.box (-7) 129 32768) (.box (-7) 131 32768) (.box (-5) 129 32768) (.box (-5) 131 32768)) (.box (-3) 67 16384) (.split (.box (-3) 129 32768) (.box (-3) 131 32768) (.box (-1) 129 32768) (.box (-1) 131 32768)) (.split (.box (-3) 133 32768) (.box (-3) 135 32768) (.box (-1) 133 32768) (.box (-1) 135 32768))) (.split (.box (-3) 69 16384) (.box (-3) 71 16384) (.split (.box (-3) 137 32768) (.box (-3) 139 32768) (.box (-1) 137 32768) (.box (-1) 139 32768)) (.split (.box (-3) 141 32768) (.box (-3) 143 32768) (.box (-1) 141 32768) (.box (-1) 143 32768)))),by decide +kernel⟩

private theorem cover18p189 : Certified face18.2 face18.1 (-1) 19 4096 :=
  ⟨(.split (.box (-3) 37 8192) (.box (-3) 39 8192) (.split (.box (-3) 73 16384) (.box (-3) 75 16384) (.split (.box (-3) 145 32768) (.box (-3) 147 32768) (.box (-1) 145 32768) (.box (-1) 147 32768)) (.box (-1) 75 16384)) (.split (.box (-3) 77 16384) (.box (-3) 79 16384) (.box (-1) 77 16384) (.box (-1) 79 16384))),by decide +kernel⟩

private theorem cover18d185 : Certified face18.2 face18.1 (-1) 9 2048 :=
  merge (-1) 9 2048 cover18p186 cover18p187 cover18p188 cover18p189

private theorem cover18p190 : Certified face18.2 face18.1 (-1) 11 2048 :=
  ⟨(.split (.box (-3) 21 4096) (.box (-3) 23 4096) (.split (.box (-3) 41 8192) (.box (-3) 43 8192) (.box (-1) 41 8192) (.box (-1) 43 8192)) (.box (-1) 23 4096)),by decide +kernel⟩

private theorem cover18d182 : Certified face18.2 face18.1 (-1) 5 1024 :=
  merge (-1) 5 1024 cover18p183 cover18p184 cover18d185 cover18p190

private theorem cover18p191 : Certified face18.2 face18.1 (-1) 7 1024 :=
  ⟨(.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.split (.box (-3) 25 4096) (.box (-3) 27 4096) (.box (-1) 25 4096) (.box (-1) 27 4096)) (.box (-1) 15 2048)),by decide +kernel⟩

private theorem cover18d179 : Certified face18.2 face18.1 (-1) 3 512 :=
  merge (-1) 3 512 cover18p180 cover18p181 cover18d182 cover18p191

private theorem cover18d147 : Certified face18.2 face18.1 (-1) 1 256 :=
  merge (-1) 1 256 cover18p148 cover18p149 cover18d150 cover18d179

private theorem cover18p192 : Certified face18.2 face18.1 (-1) 3 256 :=
  ⟨(.split (.box (-3) 5 512) (.box (-3) 7 512) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover18d144 : Certified face18.2 face18.1 (-1) 1 128 :=
  merge (-1) 1 128 cover18p145 cover18p146 cover18d147 cover18p192

private theorem cover18p193 : Certified face18.2 face18.1 (-1) 3 128 :=
  ⟨(.split (.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)) (.box (-3) 7 256) (.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))) (.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024)))),by decide +kernel⟩

private theorem cover18d121 : Certified face18.2 face18.1 (-1) 1 64 :=
  merge (-1) 1 64 cover18d122 cover18p143 cover18d144 cover18p193

private theorem cover18p194 : Certified face18.2 face18.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover18d114 : Certified face18.2 face18.1 (-1) 1 32 :=
  merge (-1) 1 32 cover18d115 cover18p120 cover18d121 cover18p194

private theorem cover18p195 : Certified face18.2 face18.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover18d111 : Certified face18.2 face18.1 (-1) 1 16 :=
  merge (-1) 1 16 cover18p112 cover18p113 cover18d114 cover18p195

private theorem cover18p196 : Certified face18.2 face18.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover18d108 : Certified face18.2 face18.1 (-1) 1 8 :=
  merge (-1) 1 8 cover18p109 cover18p110 cover18d111 cover18p196

private theorem cover18p197 : Certified face18.2 face18.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover18d105 : Certified face18.2 face18.1 (-1) 1 4 :=
  merge (-1) 1 4 cover18p106 cover18p107 cover18d108 cover18p197

private theorem cover18p198 : Certified face18.2 face18.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover18d102 : Certified face18.2 face18.1 (-1) 1 2 :=
  merge (-1) 1 2 cover18p103 cover18p104 cover18d105 cover18p198

private theorem cover18p200 : Certified face18.2 face18.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover18p202 : Certified face18.2 face18.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover18p204 : Certified face18.2 face18.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover18p206 : Certified face18.2 face18.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover18p207 : Certified face18.2 face18.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover18p208 : Certified face18.2 face18.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover18p209 : Certified face18.2 face18.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover18d205 : Certified face18.2 face18.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover18p206 cover18p207 cover18p208 cover18p209

private theorem cover18p210 : Certified face18.2 face18.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover18p211 : Certified face18.2 face18.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover18d203 : Certified face18.2 face18.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover18p204 cover18d205 cover18p210 cover18p211

private theorem cover18p212 : Certified face18.2 face18.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover18p213 : Certified face18.2 face18.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover18d201 : Certified face18.2 face18.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover18p202 cover18d203 cover18p212 cover18p213

private theorem cover18p214 : Certified face18.2 face18.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover18p215 : Certified face18.2 face18.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover18d199 : Certified face18.2 face18.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover18p200 cover18d201 cover18p214 cover18p215

private theorem cover18p224 : Certified face18.2 face18.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)) (.split (.box 1 13 4096) (.split (.box 1 29 8192) (.box 1 31 8192) (.box 3 29 8192) (.box 3 31 8192)) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover18p228 : Certified face18.2 face18.1 1 17 4096 :=
  ⟨(.split (.split (.box 1 65 16384) (.box 1 67 16384) (.box 3 65 16384) (.box 3 67 16384)) (.split (.split (.box 1 137 32768) (.box 1 139 32768) (.box 3 137 32768) (.box 3 139 32768)) (.split (.box 1 141 32768) (.box 1 143 32768) (.box 3 141 32768) (.box 3 143 32768)) (.box 3 69 16384) (.box 3 71 16384)) (.box 3 33 8192) (.box 3 35 8192)),by decide +kernel⟩

private theorem cover18p230 : Certified face18.2 face18.1 1 37 8192 :=
  ⟨(.split (.split (.box 1 145 32768) (.box 1 147 32768) (.box 3 145 32768) (.box 3 147 32768)) (.split (.box 1 149 32768) (.box 1 151 32768) (.box 3 149 32768) (.split (.box 5 301 65536) (.box 5 303 65536) (.box 7 301 65536) (.box 7 303 65536))) (.split (.box 5 145 32768) (.box 5 147 32768) (.box 7 145 32768) (.box 7 147 32768)) (.split (.box 5 149 32768) (.box 5 151 32768) (.box 7 149 32768) (.box 7 151 32768))),by decide +kernel⟩

private theorem cover18p232 : Certified face18.2 face18.1 1 77 16384 :=
  ⟨(.split (.box 1 153 32768) (.box 1 155 32768) (.split (.box 5 305 65536) (.box 5 307 65536) (.box 7 305 65536) (.box 7 307 65536)) (.split (.box 5 309 65536) (.box 5 311 65536) (.box 7 309 65536) (.box 7 311 65536))),by decide +kernel⟩

private theorem cover18p233 : Certified face18.2 face18.1 1 79 16384 :=
  ⟨(.split (.box 1 157 32768) (.box 1 159 32768) (.box 3 157 32768) (.box 3 159 32768)),by decide +kernel⟩

private theorem cover18p234 : Certified face18.2 face18.1 3 77 16384 :=
  ⟨(.split (.split (.box 9 305 65536) (.box 9 307 65536) (.box 11 305 65536) (.box 11 307 65536)) (.split (.box 9 309 65536) (.box 9 311 65536) (.box 11 309 65536) (.box 11 311 65536)) (.box 7 153 32768) (.box 7 155 32768)),by decide +kernel⟩

private theorem cover18p235 : Certified face18.2 face18.1 3 79 16384 :=
  ⟨(.split (.split (.box 9 313 65536) (.box 9 315 65536) (.box 11 313 65536) (.box 11 315 65536)) (.split (.box 9 317 65536) (.box 9 319 65536) (.box 11 317 65536) (.box 11 319 65536)) (.split (.box 13 313 65536) (.box 13 315 65536) (.box 15 313 65536) (.box 15 315 65536)) (.split (.box 13 317 65536) (.box 13 319 65536) (.box 15 317 65536) (.box 15 319 65536))),by decide +kernel⟩

private theorem cover18d231 : Certified face18.2 face18.1 1 39 8192 :=
  merge 1 39 8192 cover18p232 cover18p233 cover18p234 cover18p235

private theorem cover18p236 : Certified face18.2 face18.1 3 37 8192 :=
  ⟨(.split (.box 5 73 16384) (.box 5 75 16384) (.box 7 73 16384) (.box 7 75 16384)),by decide +kernel⟩

private theorem cover18p237 : Certified face18.2 face18.1 3 39 8192 :=
  ⟨(.split (.box 5 77 16384) (.split (.box 9 157 32768) (.box 9 159 32768) (.box 11 157 32768) (.box 11 159 32768)) (.box 7 77 16384) (.box 7 79 16384)),by decide +kernel⟩

private theorem cover18d229 : Certified face18.2 face18.1 1 19 4096 :=
  merge 1 19 4096 cover18p230 cover18d231 cover18p236 cover18p237

private theorem cover18p238 : Certified face18.2 face18.1 3 17 4096 :=
  ⟨(.box 3 17 4096),by decide +kernel⟩

private theorem cover18p239 : Certified face18.2 face18.1 3 19 4096 :=
  ⟨(.split (.box 5 37 8192) (.box 5 39 8192) (.box 7 37 8192) (.box 7 39 8192)),by decide +kernel⟩

private theorem cover18d227 : Certified face18.2 face18.1 1 9 2048 :=
  merge 1 9 2048 cover18p228 cover18d229 cover18p238 cover18p239

private theorem cover18p243 : Certified face18.2 face18.1 1 81 16384 :=
  ⟨(.box 1 81 16384),by decide +kernel⟩

private theorem cover18p244 : Certified face18.2 face18.1 1 83 16384 :=
  ⟨(.box 1 83 16384),by decide +kernel⟩

private theorem cover18p246 : Certified face18.2 face18.1 5 161 32768 :=
  ⟨(.split (.box 9 321 65536) (.box 9 323 65536) (.box 11 321 65536) (.box 11 323 65536)),by decide +kernel⟩

private theorem cover18p247 : Certified face18.2 face18.1 5 163 32768 :=
  ⟨(.split (.box 9 325 65536) (.box 9 327 65536) (.box 11 325 65536) (.box 11 327 65536)),by decide +kernel⟩

private theorem cover18p248 : Certified face18.2 face18.1 7 161 32768 :=
  ⟨(.split (.split (.box 25 641 131072) (.box 25 643 131072) (.box 27 641 131072) (.box 27 643 131072)) (.split (.box 25 645 131072) (.box 25 647 131072) (.box 27 645 131072) (.box 27 647 131072)) (.box 15 321 65536) (.split (.box 29 645 131072) (.box 29 647 131072) (.box 31 645 131072) (.box 31 647 131072))),by decide +kernel⟩

private theorem cover18p249 : Certified face18.2 face18.1 7 163 32768 :=
  ⟨(.split (.split (.box 25 649 131072) (.box 25 651 131072) (.box 27 649 131072) (.box 27 651 131072)) (.split (.box 25 653 131072) (.box 25 655 131072) (.box 27 653 131072) (.box 27 655 131072)) (.split (.box 29 649 131072) (.box 29 651 131072) (.box 31 649 131072) (.box 31 651 131072)) (.split (.box 29 653 131072) (.box 29 655 131072) (.box 31 653 131072) (.box 31 655 131072))),by decide +kernel⟩

private theorem cover18d245 : Certified face18.2 face18.1 3 81 16384 :=
  merge 3 81 16384 cover18p246 cover18p247 cover18p248 cover18p249

private theorem cover18p250 : Certified face18.2 face18.1 3 83 16384 :=
  ⟨(.split (.box 5 165 32768) (.box 5 167 32768) (.split (.box 13 329 65536) (.box 13 331 65536) (.split (.box 29 657 131072) (.box 29 659 131072) (.box 31 657 131072) (.split (.box 61 1317 262144) (.box 61 1319 262144) (.box 63 1317 262144) (.box 63 1319 262144))) (.split (.box 29 661 131072) (.box 29 663 131072) (.split (.box 61 1321 262144) (.box 61 1323 262144) (.box 63 1321 262144) (.box 63 1323 262144)) (.split (.box 61 1325 262144) (.box 61 1327 262144) (.box 63 1325 262144) (.box 63 1327 262144)))) (.split (.box 13 333 65536) (.box 13 335 65536) (.split (.box 29 665 131072) (.box 29 667 131072) (.box 31 665 131072) (.box 31 667 131072)) (.split (.box 29 669 131072) (.box 29 671 131072) (.box 31 669 131072) (.box 31 671 131072)))),by decide +kernel⟩

private theorem cover18d242 : Certified face18.2 face18.1 1 41 8192 :=
  merge 1 41 8192 cover18p243 cover18p244 cover18d245 cover18p250

private theorem cover18p251 : Certified face18.2 face18.1 1 43 8192 :=
  ⟨(.split (.box 1 85 16384) (.box 1 87 16384) (.split (.box 5 169 32768) (.box 5 171 32768) (.split (.box 13 337 65536) (.box 13 339 65536) (.box 15 337 65536) (.box 15 339 65536)) (.box 7 171 32768)) (.split (.box 5 173 32768) (.box 5 175 32768) (.box 7 173 32768) (.box 7 175 32768))),by decide +kernel⟩

private theorem cover18p253 : Certified face18.2 face18.1 5 81 16384 :=
  ⟨(.split (.split (.box 17 321 65536) (.box 17 323 65536) (.box 19 321 65536) (.box 19 323 65536)) (.split (.box 17 325 65536) (.box 17 327 65536) (.box 19 325 65536) (.box 19 327 65536)) (.box 11 161 32768) (.box 11 163 32768)),by decide +kernel⟩

private theorem cover18p255 : Certified face18.2 face18.1 9 165 32768 :=
  ⟨(.split (.split (.box 33 657 131072) (.box 33 659 131072) (.box 35 657 131072) (.box 35 659 131072)) (.split (.split (.box 65 1321 262144) (.box 65 1323 262144) (.box 67 1321 262144) (.box 67 1323 262144)) (.split (.box 65 1325 262144) (.box 65 1327 262144) (.box 67 1325 262144) (.box 67 1327 262144)) (.box 35 661 131072) (.box 35 663 131072)) (.box 19 329 65536) (.box 19 331 65536)),by decide +kernel⟩

private theorem cover18p257 : Certified face18.2 face18.1 17 333 65536 :=
  ⟨(.split (.split (.box 65 1329 262144) (.box 65 1331 262144) (.box 67 1329 262144) (.box 67 1331 262144)) (.split (.box 65 1333 262144) (.box 65 1335 262144) (.box 67 1333 262144) (.box 67 1335 262144)) (.box 35 665 131072) (.split (.box 69 1333 262144) (.box 69 1335 262144) (.box 71 1333 262144) (.box 71 1335 262144))),by decide +kernel⟩

private theorem cover18p258 : Certified face18.2 face18.1 17 335 65536 :=
  ⟨(.split (.split (.box 65 1337 262144) (.box 65 1339 262144) (.box 67 1337 262144) (.box 67 1339 262144)) (.split (.box 65 1341 262144) (.box 65 1343 262144) (.box 67 1341 262144) (.box 67 1343 262144)) (.split (.box 69 1337 262144) (.box 69 1339 262144) (.box 71 1337 262144) (.box 71 1339 262144)) (.split (.box 69 1341 262144) (.box 69 1343 262144) (.box 71 1341 262144) (.box 71 1343 262144))),by decide +kernel⟩

private theorem cover18p259 : Certified face18.2 face18.1 19 333 65536 :=
  ⟨(.split (.box 37 665 131072) (.box 37 667 131072) (.box 39 665 131072) (.box 39 667 131072)),by decide +kernel⟩

private theorem cover18p260 : Certified face18.2 face18.1 19 335 65536 :=
  ⟨(.split (.box 37 669 131072) (.box 37 671 131072) (.box 39 669 131072) (.box 39 671 131072)),by decide +kernel⟩

private theorem cover18d256 : Certified face18.2 face18.1 9 167 32768 :=
  merge 9 167 32768 cover18p257 cover18p258 cover18p259 cover18p260

private theorem cover18p261 : Certified face18.2 face18.1 11 165 32768 :=
  ⟨(.box 11 165 32768),by decide +kernel⟩

private theorem cover18p262 : Certified face18.2 face18.1 11 167 32768 :=
  ⟨(.box 11 167 32768),by decide +kernel⟩

private theorem cover18d254 : Certified face18.2 face18.1 5 83 16384 :=
  merge 5 83 16384 cover18p255 cover18d256 cover18p261 cover18p262

private theorem cover18p263 : Certified face18.2 face18.1 7 81 16384 :=
  ⟨(.box 7 81 16384),by decide +kernel⟩

private theorem cover18p264 : Certified face18.2 face18.1 7 83 16384 :=
  ⟨(.box 7 83 16384),by decide +kernel⟩

private theorem cover18d252 : Certified face18.2 face18.1 3 41 8192 :=
  merge 3 41 8192 cover18p253 cover18d254 cover18p263 cover18p264

private theorem cover18p268 : Certified face18.2 face18.1 17 337 65536 :=
  ⟨(.split (.box 33 673 131072) (.box 33 675 131072) (.split (.box 69 1345 262144) (.box 69 1347 262144) (.box 71 1345 262144) (.box 71 1347 262144)) (.split (.box 69 1349 262144) (.box 69 1351 262144) (.box 71 1349 262144) (.box 71 1351 262144))),by decide +kernel⟩

private theorem cover18p269 : Certified face18.2 face18.1 17 339 65536 :=
  ⟨(.split (.box 33 677 131072) (.box 33 679 131072) (.split (.box 69 1353 262144) (.box 69 1355 262144) (.box 71 1353 262144) (.box 71 1355 262144)) (.box 35 679 131072)),by decide +kernel⟩

private theorem cover18p270 : Certified face18.2 face18.1 19 337 65536 :=
  ⟨(.split (.split (.box 73 1345 262144) (.box 73 1347 262144) (.box 75 1345 262144) (.box 75 1347 262144)) (.split (.box 73 1349 262144) (.box 73 1351 262144) (.box 75 1349 262144) (.box 75 1351 262144)) (.box 39 673 131072) (.box 39 675 131072)),by decide +kernel⟩

private theorem cover18p271 : Certified face18.2 face18.1 19 339 65536 :=
  ⟨(.split (.split (.box 73 1353 262144) (.box 73 1355 262144) (.box 75 1353 262144) (.box 75 1355 262144)) (.split (.box 73 1357 262144) (.box 73 1359 262144) (.box 75 1357 262144) (.box 75 1359 262144)) (.box 39 677 131072) (.split (.box 77 1357 262144) (.box 77 1359 262144) (.box 79 1357 262144) (.box 79 1359 262144))),by decide +kernel⟩

private theorem cover18d267 : Certified face18.2 face18.1 9 169 32768 :=
  merge 9 169 32768 cover18p268 cover18p269 cover18p270 cover18p271

private theorem cover18p272 : Certified face18.2 face18.1 9 171 32768 :=
  ⟨(.split (.split (.box 33 681 131072) (.box 33 683 131072) (.box 35 681 131072) (.box 35 683 131072)) (.box 17 343 65536) (.split (.split (.box 73 1361 262144) (.box 73 1363 262144) (.box 75 1361 262144) (.box 75 1363 262144)) (.split (.box 73 1365 262144) (.box 73 1367 262144) (.box 75 1365 262144) (.box 75 1367 262144)) (.split (.box 77 1361 262144) (.box 77 1363 262144) (.box 79 1361 262144) (.box 79 1363 262144)) (.split (.box 77 1365 262144) (.box 77 1367 262144) (.box 79 1365 262144) (.box 79 1367 262144))) (.split (.box 37 685 131072) (.box 37 687 131072) (.split (.box 77 1369 262144) (.box 77 1371 262144) (.box 79 1369 262144) (.box 79 1371 262144)) (.box 39 687 131072))),by decide +kernel⟩

private theorem cover18p273 : Certified face18.2 face18.1 11 169 32768 :=
  ⟨(.split (.box 21 337 65536) (.box 21 339 65536) (.box 23 337 65536) (.box 23 339 65536)),by decide +kernel⟩

private theorem cover18p274 : Certified face18.2 face18.1 11 171 32768 :=
  ⟨(.split (.split (.box 41 681 131072) (.box 41 683 131072) (.box 43 681 131072) (.box 43 683 131072)) (.split (.box 41 685 131072) (.box 41 687 131072) (.box 43 685 131072) (.box 43 687 131072)) (.box 23 341 65536) (.box 23 343 65536)),by decide +kernel⟩

private theorem cover18d266 : Certified face18.2 face18.1 5 85 16384 :=
  merge 5 85 16384 cover18d267 cover18p272 cover18p273 cover18p274

private theorem cover18p276 : Certified face18.2 face18.1 9 173 32768 :=
  ⟨(.split (.box 17 345 65536) (.box 17 347 65536) (.split (.box 37 689 131072) (.box 37 691 131072) (.box 39 689 131072) (.box 39 691 131072)) (.split (.box 37 693 131072) (.box 37 695 131072) (.box 39 693 131072) (.box 39 695 131072))),by decide +kernel⟩

private theorem cover18p277 : Certified face18.2 face18.1 9 175 32768 :=
  ⟨(.split (.box 17 349 65536) (.box 17 351 65536) (.box 19 349 65536) (.box 19 351 65536)),by decide +kernel⟩

private theorem cover18p278 : Certified face18.2 face18.1 11 173 32768 :=
  ⟨(.split (.split (.box 41 689 131072) (.box 41 691 131072) (.box 43 689 131072) (.box 43 691 131072)) (.split (.box 41 693 131072) (.box 41 695 131072) (.box 43 693 131072) (.box 43 695 131072)) (.box 23 345 65536) (.box 23 347 65536)),by decide +kernel⟩

private theorem cover18p279 : Certified face18.2 face18.1 11 175 32768 :=
  ⟨(.split (.split (.box 41 697 131072) (.box 41 699 131072) (.box 43 697 131072) (.box 43 699 131072)) (.split (.box 41 701 131072) (.box 41 703 131072) (.box 43 701 131072) (.box 43 703 131072)) (.split (.box 45 697 131072) (.box 45 699 131072) (.box 47 697 131072) (.box 47 699 131072)) (.split (.box 45 701 131072) (.box 45 703 131072) (.box 47 701 131072) (.box 47 703 131072))),by decide +kernel⟩

private theorem cover18d275 : Certified face18.2 face18.1 5 87 16384 :=
  merge 5 87 16384 cover18p276 cover18p277 cover18p278 cover18p279

private theorem cover18p280 : Certified face18.2 face18.1 7 85 16384 :=
  ⟨(.split (.box 13 169 32768) (.box 13 171 32768) (.box 15 169 32768) (.box 15 171 32768)),by decide +kernel⟩

private theorem cover18p281 : Certified face18.2 face18.1 7 87 16384 :=
  ⟨(.split (.box 13 173 32768) (.split (.box 25 349 65536) (.box 25 351 65536) (.box 27 349 65536) (.box 27 351 65536)) (.box 15 173 32768) (.box 15 175 32768)),by decide +kernel⟩

private theorem cover18d265 : Certified face18.2 face18.1 3 43 8192 :=
  merge 3 43 8192 cover18d266 cover18d275 cover18p280 cover18p281

private theorem cover18d241 : Certified face18.2 face18.1 1 21 4096 :=
  merge 1 21 4096 cover18d242 cover18p251 cover18d252 cover18d265

private theorem cover18p283 : Certified face18.2 face18.1 1 45 8192 :=
  ⟨(.split (.box 1 89 16384) (.box 1 91 16384) (.box 3 89 16384) (.box 3 91 16384)),by decide +kernel⟩

private theorem cover18p284 : Certified face18.2 face18.1 1 47 8192 :=
  ⟨(.box 1 47 8192),by decide +kernel⟩

private theorem cover18p286 : Certified face18.2 face18.1 5 89 16384 :=
  ⟨(.split (.box 9 177 32768) (.box 9 179 32768) (.split (.box 21 353 65536) (.box 21 355 65536) (.split (.box 45 705 131072) (.box 45 707 131072) (.box 47 705 131072) (.box 47 707 131072)) (.box 23 355 65536)) (.split (.box 21 357 65536) (.box 21 359 65536) (.box 23 357 65536) (.box 23 359 65536))),by decide +kernel⟩

private theorem cover18p287 : Certified face18.2 face18.1 5 91 16384 :=
  ⟨(.split (.box 9 181 32768) (.box 9 183 32768) (.split (.box 21 361 65536) (.box 21 363 65536) (.box 23 361 65536) (.box 23 363 65536)) (.box 11 183 32768)),by decide +kernel⟩

private theorem cover18p288 : Certified face18.2 face18.1 7 89 16384 :=
  ⟨(.split (.split (.box 25 353 65536) (.box 25 355 65536) (.box 27 353 65536) (.box 27 355 65536)) (.split (.box 25 357 65536) (.box 25 359 65536) (.box 27 357 65536) (.box 27 359 65536)) (.box 15 177 32768) (.box 15 179 32768)),by decide +kernel⟩

private theorem cover18p289 : Certified face18.2 face18.1 7 91 16384 :=
  ⟨(.split (.split (.box 25 361 65536) (.box 25 363 65536) (.box 27 361 65536) (.box 27 363 65536)) (.split (.box 25 365 65536) (.box 25 367 65536) (.box 27 365 65536) (.box 27 367 65536)) (.box 15 181 32768) (.box 15 183 32768)),by decide +kernel⟩

private theorem cover18d285 : Certified face18.2 face18.1 3 45 8192 :=
  merge 3 45 8192 cover18p286 cover18p287 cover18p288 cover18p289

private theorem cover18p290 : Certified face18.2 face18.1 3 47 8192 :=
  ⟨(.split (.split (.box 9 185 32768) (.box 9 187 32768) (.box 11 185 32768) (.box 11 187 32768)) (.box 5 95 16384) (.split (.box 13 185 32768) (.box 13 187 32768) (.box 15 185 32768) (.box 15 187 32768)) (.split (.box 13 189 32768) (.box 13 191 32768) (.box 15 189 32768) (.box 15 191 32768))),by decide +kernel⟩

private theorem cover18d282 : Certified face18.2 face18.1 1 23 4096 :=
  merge 1 23 4096 cover18p283 cover18p284 cover18d285 cover18p290

private theorem cover18p291 : Certified face18.2 face18.1 3 21 4096 :=
  ⟨(.split (.box 5 41 8192) (.split (.box 9 85 16384) (.box 9 87 16384) (.box 11 85 16384) (.box 11 87 16384)) (.box 7 41 8192) (.box 7 43 8192)),by decide +kernel⟩

private theorem cover18p292 : Certified face18.2 face18.1 3 23 4096 :=
  ⟨(.split (.split (.box 9 89 16384) (.box 9 91 16384) (.box 11 89 16384) (.box 11 91 16384)) (.split (.split (.box 17 185 32768) (.box 17 187 32768) (.box 19 185 32768) (.box 19 187 32768)) (.split (.box 17 189 32768) (.box 17 191 32768) (.box 19 189 32768) (.box 19 191 32768)) (.box 11 93 16384) (.box 11 95 16384)) (.box 7 45 8192) (.box 7 47 8192)),by decide +kernel⟩

private theorem cover18d240 : Certified face18.2 face18.1 1 11 2048 :=
  merge 1 11 2048 cover18d241 cover18d282 cover18p291 cover18p292

private theorem cover18p293 : Certified face18.2 face18.1 3 9 2048 :=
  ⟨(.split (.box 5 17 4096) (.box 5 19 4096) (.box 7 17 4096) (.box 7 19 4096)),by decide +kernel⟩

private theorem cover18p294 : Certified face18.2 face18.1 3 11 2048 :=
  ⟨(.split (.box 5 21 4096) (.box 5 23 4096) (.box 7 21 4096) (.box 7 23 4096)),by decide +kernel⟩

private theorem cover18d226 : Certified face18.2 face18.1 1 5 1024 :=
  merge 1 5 1024 cover18d227 cover18d240 cover18p293 cover18p294

private theorem cover18p297 : Certified face18.2 face18.1 1 25 4096 :=
  ⟨(.split (.box 1 49 8192) (.box 1 51 8192) (.split (.box 5 97 16384) (.box 5 99 16384) (.split (.box 13 193 32768) (.box 13 195 32768) (.box 15 193 32768) (.box 15 195 32768)) (.box 7 99 16384)) (.split (.box 5 101 16384) (.box 5 103 16384) (.box 7 101 16384) (.box 7 103 16384))),by decide +kernel⟩

private theorem cover18p298 : Certified face18.2 face18.1 1 27 4096 :=
  ⟨(.split (.box 1 53 8192) (.box 1 55 8192) (.box 3 53 8192) (.box 3 55 8192)),by decide +kernel⟩

private theorem cover18p299 : Certified face18.2 face18.1 3 25 4096 :=
  ⟨(.split (.split (.split (.box 17 193 32768) (.box 17 195 32768) (.box 19 193 32768) (.box 19 195 32768)) (.split (.box 17 197 32768) (.box 17 199 32768) (.box 19 197 32768) (.box 19 199 32768)) (.box 11 97 16384) (.box 11 99 16384)) (.split (.box 9 101 16384) (.box 9 103 16384) (.box 11 101 16384) (.box 11 103 16384)) (.box 7 49 8192) (.split (.box 13 101 16384) (.box 13 103 16384) (.box 15 101 16384) (.box 15 103 16384))),by decide +kernel⟩

private theorem cover18p300 : Certified face18.2 face18.1 3 27 4096 :=
  ⟨(.split (.split (.box 9 105 16384) (.box 9 107 16384) (.box 11 105 16384) (.box 11 107 16384)) (.split (.box 9 109 16384) (.box 9 111 16384) (.box 11 109 16384) (.box 11 111 16384)) (.split (.box 13 105 16384) (.box 13 107 16384) (.box 15 105 16384) (.box 15 107 16384)) (.split (.box 13 109 16384) (.box 13 111 16384) (.box 15 109 16384) (.box 15 111 16384))),by decide +kernel⟩

private theorem cover18d296 : Certified face18.2 face18.1 1 13 2048 :=
  merge 1 13 2048 cover18p297 cover18p298 cover18p299 cover18p300

private theorem cover18p301 : Certified face18.2 face18.1 1 15 2048 :=
  ⟨(.split (.split (.box 1 57 8192) (.box 1 59 8192) (.box 3 57 8192) (.box 3 59 8192)) (.box 1 31 4096) (.split (.box 5 57 8192) (.box 5 59 8192) (.split (.box 13 113 16384) (.box 13 115 16384) (.box 15 113 16384) (.box 15 115 16384)) (.box 7 59 8192)) (.split (.box 5 61 8192) (.box 5 63 8192) (.box 7 61 8192) (.box 7 63 8192))),by decide +kernel⟩

private theorem cover18p302 : Certified face18.2 face18.1 3 13 2048 :=
  ⟨(.split (.split (.box 9 49 8192) (.box 9 51 8192) (.box 11 49 8192) (.box 11 51 8192)) (.split (.box 9 53 8192) (.box 9 55 8192) (.box 11 53 8192) (.box 11 55 8192)) (.box 7 25 4096) (.box 7 27 4096)),by decide +kernel⟩

private theorem cover18p303 : Certified face18.2 face18.1 3 15 2048 :=
  ⟨(.split (.split (.box 9 57 8192) (.box 9 59 8192) (.box 11 57 8192) (.box 11 59 8192)) (.split (.box 9 61 8192) (.box 9 63 8192) (.box 11 61 8192) (.box 11 63 8192)) (.box 7 29 4096) (.box 7 31 4096)),by decide +kernel⟩

private theorem cover18d295 : Certified face18.2 face18.1 1 7 1024 :=
  merge 1 7 1024 cover18d296 cover18p301 cover18p302 cover18p303

private theorem cover18p304 : Certified face18.2 face18.1 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem cover18p305 : Certified face18.2 face18.1 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem cover18d225 : Certified face18.2 face18.1 1 3 512 :=
  merge 1 3 512 cover18d226 cover18d295 cover18p304 cover18p305

private theorem cover18p306 : Certified face18.2 face18.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover18p307 : Certified face18.2 face18.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover18d223 : Certified face18.2 face18.1 1 1 256 :=
  merge 1 1 256 cover18p224 cover18d225 cover18p306 cover18p307

private theorem cover18p310 : Certified face18.2 face18.1 1 9 1024 :=
  ⟨(.split (.split (.box 1 33 4096) (.box 1 35 4096) (.split (.box 5 65 8192) (.box 5 67 8192) (.box 7 65 8192) (.box 7 67 8192)) (.box 3 35 4096)) (.split (.box 1 37 4096) (.box 1 39 4096) (.box 3 37 4096) (.box 3 39 4096)) (.split (.split (.box 9 65 8192) (.box 9 67 8192) (.box 11 65 8192) (.box 11 67 8192)) (.split (.box 9 69 8192) (.box 9 71 8192) (.box 11 69 8192) (.box 11 71 8192)) (.box 7 33 4096) (.box 7 35 4096)) (.split (.split (.box 9 73 8192) (.box 9 75 8192) (.box 11 73 8192) (.box 11 75 8192)) (.box 5 39 4096) (.box 7 37 4096) (.box 7 39 4096))),by decide +kernel⟩

private theorem cover18p311 : Certified face18.2 face18.1 1 11 1024 :=
  ⟨(.split (.split (.box 1 41 4096) (.box 1 43 4096) (.box 3 41 4096) (.box 3 43 4096)) (.box 1 23 2048) (.split (.box 5 41 4096) (.box 5 43 4096) (.box 7 41 4096) (.box 7 43 4096)) (.split (.box 5 45 4096) (.box 5 47 4096) (.box 7 45 4096) (.box 7 47 4096))),by decide +kernel⟩

private theorem cover18p312 : Certified face18.2 face18.1 3 9 1024 :=
  ⟨(.split (.split (.box 9 33 4096) (.box 9 35 4096) (.box 11 33 4096) (.box 11 35 4096)) (.split (.box 9 37 4096) (.box 9 39 4096) (.box 11 37 4096) (.box 11 39 4096)) (.box 7 17 2048) (.box 7 19 2048)),by decide +kernel⟩

private theorem cover18p313 : Certified face18.2 face18.1 3 11 1024 :=
  ⟨(.split (.split (.box 9 41 4096) (.box 9 43 4096) (.box 11 41 4096) (.box 11 43 4096)) (.split (.box 9 45 4096) (.box 9 47 4096) (.box 11 45 4096) (.box 11 47 4096)) (.box 7 21 2048) (.box 7 23 2048)),by decide +kernel⟩

private theorem cover18d309 : Certified face18.2 face18.1 1 5 512 :=
  merge 1 5 512 cover18p310 cover18p311 cover18p312 cover18p313

private theorem cover18p314 : Certified face18.2 face18.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.split (.box 5 49 4096) (.box 5 51 4096) (.box 7 49 4096) (.box 7 51 4096)) (.split (.box 5 53 4096) (.box 5 55 4096) (.box 7 53 4096) (.box 7 55 4096))) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover18p315 : Certified face18.2 face18.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover18p316 : Certified face18.2 face18.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover18d308 : Certified face18.2 face18.1 1 3 256 :=
  merge 1 3 256 cover18d309 cover18p314 cover18p315 cover18p316

private theorem cover18p317 : Certified face18.2 face18.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover18p318 : Certified face18.2 face18.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover18d222 : Certified face18.2 face18.1 1 1 128 :=
  merge 1 1 128 cover18d223 cover18d308 cover18p317 cover18p318

private theorem cover18p321 : Certified face18.2 face18.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover18p322 : Certified face18.2 face18.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover18p323 : Certified face18.2 face18.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover18p324 : Certified face18.2 face18.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.split (.box 9 45 2048) (.box 9 47 2048) (.box 11 45 2048) (.box 11 47 2048)) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover18d320 : Certified face18.2 face18.1 1 5 256 :=
  merge 1 5 256 cover18p321 cover18p322 cover18p323 cover18p324

private theorem cover18p326 : Certified face18.2 face18.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover18p327 : Certified face18.2 face18.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover18p328 : Certified face18.2 face18.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover18p329 : Certified face18.2 face18.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover18d325 : Certified face18.2 face18.1 1 7 256 :=
  merge 1 7 256 cover18p326 cover18p327 cover18p328 cover18p329

private theorem cover18p330 : Certified face18.2 face18.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover18p331 : Certified face18.2 face18.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover18d319 : Certified face18.2 face18.1 1 3 128 :=
  merge 1 3 128 cover18d320 cover18d325 cover18p330 cover18p331

private theorem cover18p332 : Certified face18.2 face18.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover18p333 : Certified face18.2 face18.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover18d221 : Certified face18.2 face18.1 1 1 64 :=
  merge 1 1 64 cover18d222 cover18d319 cover18p332 cover18p333

private theorem cover18p334 : Certified face18.2 face18.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover18p335 : Certified face18.2 face18.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover18p336 : Certified face18.2 face18.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover18d220 : Certified face18.2 face18.1 1 1 32 :=
  merge 1 1 32 cover18d221 cover18p334 cover18p335 cover18p336

private theorem cover18p337 : Certified face18.2 face18.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover18p338 : Certified face18.2 face18.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover18p339 : Certified face18.2 face18.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover18d219 : Certified face18.2 face18.1 1 1 16 :=
  merge 1 1 16 cover18d220 cover18p337 cover18p338 cover18p339

private theorem cover18p340 : Certified face18.2 face18.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover18p341 : Certified face18.2 face18.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover18p342 : Certified face18.2 face18.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover18d218 : Certified face18.2 face18.1 1 1 8 :=
  merge 1 1 8 cover18d219 cover18p340 cover18p341 cover18p342

private theorem cover18p343 : Certified face18.2 face18.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover18p344 : Certified face18.2 face18.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover18p345 : Certified face18.2 face18.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover18d217 : Certified face18.2 face18.1 1 1 4 :=
  merge 1 1 4 cover18d218 cover18p343 cover18p344 cover18p345

private theorem cover18p346 : Certified face18.2 face18.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover18p347 : Certified face18.2 face18.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover18p348 : Certified face18.2 face18.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover18d216 : Certified face18.2 face18.1 1 1 2 :=
  merge 1 1 2 cover18d217 cover18p346 cover18p347 cover18p348

private theorem cover18d0 : Certified face18.2 face18.1 0 0 1 :=
  merge 0 0 1 cover18d1 cover18d102 cover18d199 cover18d216

theorem cover18 : Certified face18.2 face18.1 0 0 1 := cover18d0

end Page.Affine.Box
