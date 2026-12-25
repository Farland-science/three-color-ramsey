module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover12p2 : Certified face12.2 face12.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover12p3 : Certified face12.2 face12.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover12p4 : Certified face12.2 face12.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover12p6 : Certified face12.2 face12.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover12p7 : Certified face12.2 face12.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover12p8 : Certified face12.2 face12.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.box (-7) (-9) 32) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover12p10 : Certified face12.2 face12.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover12p12 : Certified face12.2 face12.1 (-7) (-3) 32 :=
  ⟨(.split (.split (.box (-31) (-15) 128) (.box (-31) (-13) 128) (.box (-29) (-15) 128) (.box (-29) (-13) 128)) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.split (.box (-27) (-15) 128) (.box (-27) (-13) 128) (.box (-25) (-15) 128) (.box (-25) (-13) 128)) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover12p13 : Certified face12.2 face12.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover12p14 : Certified face12.2 face12.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover12p15 : Certified face12.2 face12.1 (-5) (-1) 32 :=
  ⟨(.split (.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.split (.box (-43) (-15) 256) (.box (-43) (-13) 256) (.box (-41) (-15) 256) (.box (-41) (-13) 256)) (.box (-21) (-5) 128)) (.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)) (.split (.split (.box (-39) (-15) 256) (.box (-39) (-13) 256) (.box (-37) (-15) 256) (.box (-37) (-13) 256)) (.box (-19) (-5) 128) (.split (.box (-35) (-15) 256) (.box (-35) (-13) 256) (.box (-33) (-15) 256) (.box (-33) (-13) 256)) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))) (.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128))),by decide +kernel⟩

private theorem cover12d11 : Certified face12.2 face12.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover12p12 cover12p13 cover12p14 cover12p15

private theorem cover12p16 : Certified face12.2 face12.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.box (-7) (-9) 64) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover12p18 : Certified face12.2 face12.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover12p20 : Certified face12.2 face12.1 (-7) (-3) 64 :=
  ⟨(.split (.split (.box (-31) (-15) 256) (.box (-31) (-13) 256) (.box (-29) (-15) 256) (.box (-29) (-13) 256)) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.split (.box (-55) (-19) 512) (.box (-55) (-17) 512) (.box (-53) (-19) 512) (.box (-53) (-17) 512)) (.box (-25) (-11) 256) (.split (.box (-51) (-19) 512) (.box (-51) (-17) 512) (.box (-49) (-19) 512) (.box (-49) (-17) 512)))),by decide +kernel⟩

private theorem cover12p21 : Certified face12.2 face12.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover12p22 : Certified face12.2 face12.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.split (.box (-47) (-19) 512) (.box (-47) (-17) 512) (.box (-45) (-19) 512) (.box (-45) (-17) 512)) (.box (-21) (-11) 256) (.split (.box (-43) (-19) 512) (.box (-43) (-17) 512) (.box (-41) (-19) 512) (.box (-41) (-17) 512))) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover12p24 : Certified face12.2 face12.1 (-11) (-3) 128 :=
  ⟨(.split (.split (.box (-47) (-15) 512) (.box (-47) (-13) 512) (.box (-45) (-15) 512) (.box (-45) (-13) 512)) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.split (.box (-43) (-15) 512) (.box (-43) (-13) 512) (.box (-41) (-15) 512) (.box (-41) (-13) 512)) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover12p25 : Certified face12.2 face12.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover12p27 : Certified face12.2 face12.1 (-19) (-7) 256 :=
  ⟨(.split (.box (-39) (-15) 512) (.split (.box (-79) (-27) 1024) (.box (-79) (-25) 1024) (.box (-77) (-27) 1024) (.box (-77) (-25) 1024)) (.box (-37) (-15) 512) (.split (.box (-75) (-27) 1024) (.box (-75) (-25) 1024) (.box (-73) (-27) 1024) (.box (-73) (-25) 1024))),by decide +kernel⟩

private theorem cover12p28 : Certified face12.2 face12.1 (-19) (-5) 256 :=
  ⟨(.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)),by decide +kernel⟩

private theorem cover12p29 : Certified face12.2 face12.1 (-17) (-7) 256 :=
  ⟨(.split (.box (-35) (-15) 512) (.split (.box (-71) (-27) 1024) (.box (-71) (-25) 1024) (.box (-69) (-27) 1024) (.box (-69) (-25) 1024)) (.box (-33) (-15) 512) (.box (-33) (-13) 512)),by decide +kernel⟩

private theorem cover12p30 : Certified face12.2 face12.1 (-17) (-5) 256 :=
  ⟨(.split (.split (.box (-71) (-23) 1024) (.box (-71) (-21) 1024) (.box (-69) (-23) 1024) (.box (-69) (-21) 1024)) (.split (.box (-71) (-19) 1024) (.box (-71) (-17) 1024) (.box (-69) (-19) 1024) (.box (-69) (-17) 1024)) (.split (.box (-67) (-23) 1024) (.box (-67) (-21) 1024) (.box (-65) (-23) 1024) (.split (.box (-131) (-43) 2048) (.box (-131) (-41) 2048) (.box (-129) (-43) 2048) (.box (-129) (-41) 2048))) (.split (.box (-67) (-19) 1024) (.box (-67) (-17) 1024) (.split (.box (-131) (-39) 2048) (.box (-131) (-37) 2048) (.box (-129) (-39) 2048) (.box (-129) (-37) 2048)) (.box (-65) (-17) 1024))),by decide +kernel⟩

private theorem cover12d26 : Certified face12.2 face12.1 (-9) (-3) 128 :=
  merge (-9) (-3) 128 cover12p27 cover12p28 cover12p29 cover12p30

private theorem cover12p31 : Certified face12.2 face12.1 (-9) (-1) 128 :=
  ⟨(.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem cover12d23 : Certified face12.2 face12.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover12p24 cover12p25 cover12d26 cover12p31

private theorem cover12d19 : Certified face12.2 face12.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover12p20 cover12p21 cover12p22 cover12d23

private theorem cover12p32 : Certified face12.2 face12.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover12p34 : Certified face12.2 face12.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover12p37 : Certified face12.2 face12.1 (-15) (-7) 256 :=
  ⟨(.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)),by decide +kernel⟩

private theorem cover12p39 : Certified face12.2 face12.1 (-31) (-11) 512 :=
  ⟨(.split (.box (-63) (-23) 1024) (.split (.box (-127) (-43) 2048) (.box (-127) (-41) 2048) (.box (-125) (-43) 2048) (.box (-125) (-41) 2048)) (.box (-61) (-23) 1024) (.split (.box (-123) (-43) 2048) (.box (-123) (-41) 2048) (.box (-121) (-43) 2048) (.box (-121) (-41) 2048))),by decide +kernel⟩

private theorem cover12p40 : Certified face12.2 face12.1 (-31) (-9) 512 :=
  ⟨(.split (.split (.box (-127) (-39) 2048) (.box (-127) (-37) 2048) (.box (-125) (-39) 2048) (.box (-125) (-37) 2048)) (.box (-63) (-17) 1024) (.split (.box (-123) (-39) 2048) (.box (-123) (-37) 2048) (.box (-121) (-39) 2048) (.box (-121) (-37) 2048)) (.box (-61) (-17) 1024)),by decide +kernel⟩

private theorem cover12p41 : Certified face12.2 face12.1 (-29) (-11) 512 :=
  ⟨(.split (.box (-59) (-23) 1024) (.box (-59) (-21) 1024) (.box (-57) (-23) 1024) (.box (-57) (-21) 1024)),by decide +kernel⟩

private theorem cover12p42 : Certified face12.2 face12.1 (-29) (-9) 512 :=
  ⟨(.split (.split (.box (-119) (-39) 2048) (.box (-119) (-37) 2048) (.box (-117) (-39) 2048) (.box (-117) (-37) 2048)) (.split (.box (-119) (-35) 2048) (.box (-119) (-33) 2048) (.box (-117) (-35) 2048) (.box (-117) (-33) 2048)) (.split (.box (-115) (-39) 2048) (.split (.box (-231) (-75) 4096) (.box (-231) (-73) 4096) (.box (-229) (-75) 4096) (.box (-229) (-73) 4096)) (.box (-113) (-39) 2048) (.split (.box (-227) (-75) 4096) (.box (-227) (-73) 4096) (.box (-225) (-75) 4096) (.split (.box (-451) (-147) 8192) (.box (-451) (-145) 8192) (.box (-449) (-147) 8192) (.box (-449) (-145) 8192)))) (.split (.split (.box (-231) (-71) 4096) (.box (-231) (-69) 4096) (.box (-229) (-71) 4096) (.box (-229) (-69) 4096)) (.box (-115) (-33) 2048) (.split (.box (-227) (-71) 4096) (.box (-227) (-69) 4096) (.box (-225) (-71) 4096) (.box (-225) (-69) 4096)) (.box (-113) (-33) 2048))),by decide +kernel⟩

private theorem cover12d38 : Certified face12.2 face12.1 (-15) (-5) 256 :=
  merge (-15) (-5) 256 cover12p39 cover12p40 cover12p41 cover12p42

private theorem cover12p43 : Certified face12.2 face12.1 (-13) (-7) 256 :=
  ⟨(.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)),by decide +kernel⟩

private theorem cover12p45 : Certified face12.2 face12.1 (-27) (-11) 512 :=
  ⟨(.split (.box (-55) (-23) 1024) (.box (-55) (-21) 1024) (.box (-53) (-23) 1024) (.box (-53) (-21) 1024)),by decide +kernel⟩

private theorem cover12p47 : Certified face12.2 face12.1 (-55) (-19) 1024 :=
  ⟨(.split (.box (-111) (-39) 2048) (.split (.box (-223) (-75) 4096) (.split (.box (-447) (-147) 8192) (.box (-447) (-145) 8192) (.box (-445) (-147) 8192) (.box (-445) (-145) 8192)) (.box (-221) (-75) 4096) (.split (.box (-443) (-147) 8192) (.box (-443) (-145) 8192) (.box (-441) (-147) 8192) (.box (-441) (-145) 8192))) (.box (-109) (-39) 2048) (.split (.box (-219) (-75) 4096) (.box (-219) (-73) 4096) (.box (-217) (-75) 4096) (.box (-217) (-73) 4096))),by decide +kernel⟩

private theorem cover12p49 : Certified face12.2 face12.1 (-111) (-35) 2048 :=
  ⟨(.split (.box (-223) (-71) 4096) (.box (-223) (-69) 4096) (.box (-221) (-71) 4096) (.box (-221) (-69) 4096)),by decide +kernel⟩

private theorem cover12p50 : Certified face12.2 face12.1 (-111) (-33) 2048 :=
  ⟨(.box (-111) (-33) 2048),by decide +kernel⟩

private theorem cover12p51 : Certified face12.2 face12.1 (-109) (-35) 2048 :=
  ⟨(.split (.split (.box (-439) (-143) 8192) (.box (-439) (-141) 8192) (.box (-437) (-143) 8192) (.box (-437) (-141) 8192)) (.split (.box (-439) (-139) 8192) (.box (-439) (-137) 8192) (.box (-437) (-139) 8192) (.box (-437) (-137) 8192)) (.split (.box (-435) (-143) 8192) (.split (.box (-871) (-283) 16384) (.box (-871) (-281) 16384) (.box (-869) (-283) 16384) (.box (-869) (-281) 16384)) (.box (-433) (-143) 8192) (.split (.box (-867) (-283) 16384) (.box (-867) (-281) 16384) (.box (-865) (-283) 16384) (.box (-865) (-281) 16384))) (.split (.split (.box (-871) (-279) 16384) (.box (-871) (-277) 16384) (.box (-869) (-279) 16384) (.box (-869) (-277) 16384)) (.box (-435) (-137) 8192) (.split (.box (-867) (-279) 16384) (.box (-867) (-277) 16384) (.box (-865) (-279) 16384) (.box (-865) (-277) 16384)) (.box (-433) (-137) 8192))),by decide +kernel⟩

private theorem cover12p52 : Certified face12.2 face12.1 (-109) (-33) 2048 :=
  ⟨(.split (.box (-219) (-67) 4096) (.box (-219) (-65) 4096) (.box (-217) (-67) 4096) (.box (-217) (-65) 4096)),by decide +kernel⟩

private theorem cover12d48 : Certified face12.2 face12.1 (-55) (-17) 1024 :=
  merge (-55) (-17) 1024 cover12p49 cover12p50 cover12p51 cover12p52

private theorem cover12p53 : Certified face12.2 face12.1 (-53) (-19) 1024 :=
  ⟨(.split (.box (-107) (-39) 2048) (.split (.box (-215) (-75) 4096) (.box (-215) (-73) 4096) (.box (-213) (-75) 4096) (.box (-213) (-73) 4096)) (.box (-105) (-39) 2048) (.box (-105) (-37) 2048)),by decide +kernel⟩

private theorem cover12p56 : Certified face12.2 face12.1 (-215) (-71) 4096 :=
  ⟨(.split (.box (-431) (-143) 8192) (.split (.box (-863) (-283) 16384) (.box (-863) (-281) 16384) (.box (-861) (-283) 16384) (.box (-861) (-281) 16384)) (.box (-429) (-143) 8192) (.split (.box (-859) (-283) 16384) (.box (-859) (-281) 16384) (.box (-857) (-283) 16384) (.box (-857) (-281) 16384))),by decide +kernel⟩

private theorem cover12p58 : Certified face12.2 face12.1 (-431) (-139) 8192 :=
  ⟨(.split (.box (-863) (-279) 16384) (.box (-863) (-277) 16384) (.split (.box (-1723) (-559) 32768) (.box (-1723) (-557) 32768) (.box (-1721) (-559) 32768) (.box (-1721) (-557) 32768)) (.split (.box (-1723) (-555) 32768) (.box (-1723) (-553) 32768) (.box (-1721) (-555) 32768) (.box (-1721) (-553) 32768))),by decide +kernel⟩

private theorem cover12p59 : Certified face12.2 face12.1 (-431) (-137) 8192 :=
  ⟨(.box (-431) (-137) 8192),by decide +kernel⟩

private theorem cover12p60 : Certified face12.2 face12.1 (-429) (-139) 8192 :=
  ⟨(.split (.split (.box (-1719) (-559) 32768) (.box (-1719) (-557) 32768) (.box (-1717) (-559) 32768) (.box (-1717) (-557) 32768)) (.split (.box (-1719) (-555) 32768) (.box (-1719) (-553) 32768) (.box (-1717) (-555) 32768) (.box (-1717) (-553) 32768)) (.split (.box (-1715) (-559) 32768) (.split (.box (-3431) (-1115) 65536) (.box (-3431) (-1113) 65536) (.box (-3429) (-1115) 65536) (.box (-3429) (-1113) 65536)) (.box (-1713) (-559) 32768) (.split (.box (-3427) (-1115) 65536) (.box (-3427) (-1113) 65536) (.box (-3425) (-1115) 65536) (.box (-3425) (-1113) 65536))) (.split (.split (.box (-3431) (-1111) 65536) (.box (-3431) (-1109) 65536) (.box (-3429) (-1111) 65536) (.box (-3429) (-1109) 65536)) (.box (-1715) (-553) 32768) (.split (.box (-3427) (-1111) 65536) (.box (-3427) (-1109) 65536) (.box (-3425) (-1111) 65536) (.box (-3425) (-1109) 65536)) (.box (-1713) (-553) 32768))),by decide +kernel⟩

private theorem cover12p61 : Certified face12.2 face12.1 (-429) (-137) 8192 :=
  ⟨(.split (.box (-859) (-275) 16384) (.box (-859) (-273) 16384) (.box (-857) (-275) 16384) (.box (-857) (-273) 16384)),by decide +kernel⟩

private theorem cover12d57 : Certified face12.2 face12.1 (-215) (-69) 4096 :=
  merge (-215) (-69) 4096 cover12p58 cover12p59 cover12p60 cover12p61

private theorem cover12p62 : Certified face12.2 face12.1 (-213) (-71) 4096 :=
  ⟨(.split (.box (-427) (-143) 8192) (.box (-427) (-141) 8192) (.box (-425) (-143) 8192) (.box (-425) (-141) 8192)),by decide +kernel⟩

private theorem cover12p65 : Certified face12.2 face12.1 (-855) (-279) 16384 :=
  ⟨(.split (.box (-1711) (-559) 32768) (.box (-1711) (-557) 32768) (.box (-1709) (-559) 32768) (.box (-1709) (-557) 32768)),by decide +kernel⟩

private theorem cover12p66 : Certified face12.2 face12.1 (-855) (-277) 16384 :=
  ⟨(.split (.box (-1711) (-555) 32768) (.box (-1711) (-553) 32768) (.split (.box (-3419) (-1111) 65536) (.box (-3419) (-1109) 65536) (.box (-3417) (-1111) 65536) (.box (-3417) (-1109) 65536)) (.split (.box (-3419) (-1107) 65536) (.box (-3419) (-1105) 65536) (.box (-3417) (-1107) 65536) (.box (-3417) (-1105) 65536))),by decide +kernel⟩

private theorem cover12p67 : Certified face12.2 face12.1 (-853) (-279) 16384 :=
  ⟨(.split (.box (-1707) (-559) 32768) (.box (-1707) (-557) 32768) (.box (-1705) (-559) 32768) (.box (-1705) (-557) 32768)),by decide +kernel⟩

private theorem cover12p69 : Certified face12.2 face12.1 (-1707) (-555) 32768 :=
  ⟨(.split (.box (-3415) (-1111) 65536) (.split (.box (-6831) (-2219) 131072) (.box (-6831) (-2217) 131072) (.box (-6829) (-2219) 131072) (.box (-6829) (-2217) 131072)) (.box (-3413) (-1111) 65536) (.split (.box (-6827) (-2219) 131072) (.box (-6827) (-2217) 131072) (.box (-6825) (-2219) 131072) (.box (-6825) (-2217) 131072))),by decide +kernel⟩

private theorem cover12p70 : Certified face12.2 face12.1 (-1707) (-553) 32768 :=
  ⟨(.split (.split (.box (-6831) (-2215) 131072) (.box (-6831) (-2213) 131072) (.box (-6829) (-2215) 131072) (.box (-6829) (-2213) 131072)) (.box (-3415) (-1105) 65536) (.split (.box (-6827) (-2215) 131072) (.box (-6827) (-2213) 131072) (.box (-6825) (-2215) 131072) (.box (-6825) (-2213) 131072)) (.box (-3413) (-1105) 65536)),by decide +kernel⟩

private theorem cover12p71 : Certified face12.2 face12.1 (-1705) (-555) 32768 :=
  ⟨(.split (.box (-3411) (-1111) 65536) (.split (.box (-6823) (-2219) 131072) (.box (-6823) (-2217) 131072) (.box (-6821) (-2219) 131072) (.box (-6821) (-2217) 131072)) (.box (-3409) (-1111) 65536) (.split (.box (-6819) (-2219) 131072) (.box (-6819) (-2217) 131072) (.box (-6817) (-2219) 131072) (.box (-6817) (-2217) 131072))),by decide +kernel⟩

private theorem cover12p72 : Certified face12.2 face12.1 (-1705) (-553) 32768 :=
  ⟨(.split (.split (.box (-6823) (-2215) 131072) (.box (-6823) (-2213) 131072) (.box (-6821) (-2215) 131072) (.box (-6821) (-2213) 131072)) (.box (-3411) (-1105) 65536) (.split (.split (.box (-13639) (-4431) 262144) (.box (-13639) (-4429) 262144) (.box (-13637) (-4431) 262144) (.box (-13637) (-4429) 262144)) (.split (.box (-13639) (-4427) 262144) (.box (-13639) (-4425) 262144) (.box (-13637) (-4427) 262144) (.box (-13637) (-4425) 262144)) (.split (.box (-13635) (-4431) 262144) (.box (-13635) (-4429) 262144) (.box (-13633) (-4431) 262144) (.box (-13633) (-4429) 262144)) (.split (.box (-13635) (-4427) 262144) (.box (-13635) (-4425) 262144) (.box (-13633) (-4427) 262144) (.box (-13633) (-4425) 262144))) (.split (.box (-6819) (-2211) 131072) (.box (-6819) (-2209) 131072) (.box (-6817) (-2211) 131072) (.box (-6817) (-2209) 131072))),by decide +kernel⟩

private theorem cover12d68 : Certified face12.2 face12.1 (-853) (-277) 16384 :=
  merge (-853) (-277) 16384 cover12p69 cover12p70 cover12p71 cover12p72

private theorem cover12d64 : Certified face12.2 face12.1 (-427) (-139) 8192 :=
  merge (-427) (-139) 8192 cover12p65 cover12p66 cover12p67 cover12d68

private theorem cover12p73 : Certified face12.2 face12.1 (-427) (-137) 8192 :=
  ⟨(.split (.box (-855) (-275) 16384) (.box (-855) (-273) 16384) (.split (.box (-1707) (-551) 32768) (.box (-1707) (-549) 32768) (.box (-1705) (-551) 32768) (.box (-1705) (-549) 32768)) (.box (-853) (-273) 16384)),by decide +kernel⟩

private theorem cover12p75 : Certified face12.2 face12.1 (-851) (-279) 16384 :=
  ⟨(.box (-851) (-279) 16384),by decide +kernel⟩

private theorem cover12p77 : Certified face12.2 face12.1 (-1703) (-555) 32768 :=
  ⟨(.split (.box (-3407) (-1111) 65536) (.box (-3407) (-1109) 65536) (.box (-3405) (-1111) 65536) (.box (-3405) (-1109) 65536)),by decide +kernel⟩

private theorem cover12p79 : Certified face12.2 face12.1 (-3407) (-1107) 65536 :=
  ⟨(.split (.split (.box (-13631) (-4431) 262144) (.box (-13631) (-4429) 262144) (.box (-13629) (-4431) 262144) (.box (-13629) (-4429) 262144)) (.split (.box (-13631) (-4427) 262144) (.box (-13631) (-4425) 262144) (.box (-13629) (-4427) 262144) (.box (-13629) (-4425) 262144)) (.box (-6813) (-2215) 131072) (.box (-6813) (-2213) 131072)),by decide +kernel⟩

private theorem cover12p80 : Certified face12.2 face12.1 (-3407) (-1105) 65536 :=
  ⟨(.split (.box (-6815) (-2211) 131072) (.box (-6815) (-2209) 131072) (.box (-6813) (-2211) 131072) (.box (-6813) (-2209) 131072)),by decide +kernel⟩

private theorem cover12p81 : Certified face12.2 face12.1 (-3405) (-1107) 65536 :=
  ⟨(.split (.box (-6811) (-2215) 131072) (.split (.box (-13623) (-4427) 262144) (.box (-13623) (-4425) 262144) (.box (-13621) (-4427) 262144) (.box (-13621) (-4425) 262144)) (.box (-6809) (-2215) 131072) (.split (.box (-13619) (-4427) 262144) (.box (-13619) (-4425) 262144) (.box (-13617) (-4427) 262144) (.box (-13617) (-4425) 262144))),by decide +kernel⟩

private theorem cover12p82 : Certified face12.2 face12.1 (-3405) (-1105) 65536 :=
  ⟨(.split (.split (.box (-13623) (-4423) 262144) (.box (-13623) (-4421) 262144) (.box (-13621) (-4423) 262144) (.box (-13621) (-4421) 262144)) (.box (-6811) (-2209) 131072) (.split (.box (-13619) (-4423) 262144) (.box (-13619) (-4421) 262144) (.box (-13617) (-4423) 262144) (.box (-13617) (-4421) 262144)) (.box (-6809) (-2209) 131072)),by decide +kernel⟩

private theorem cover12d78 : Certified face12.2 face12.1 (-1703) (-553) 32768 :=
  merge (-1703) (-553) 32768 cover12p79 cover12p80 cover12p81 cover12p82

private theorem cover12p83 : Certified face12.2 face12.1 (-1701) (-555) 32768 :=
  ⟨(.box (-1701) (-555) 32768),by decide +kernel⟩

private theorem cover12p84 : Certified face12.2 face12.1 (-1701) (-553) 32768 :=
  ⟨(.split (.split (.box (-6807) (-2215) 131072) (.split (.box (-13615) (-4427) 262144) (.box (-13615) (-4425) 262144) (.box (-13613) (-4427) 262144) (.box (-13613) (-4425) 262144)) (.box (-6805) (-2215) 131072) (.box (-6805) (-2213) 131072)) (.split (.split (.box (-13615) (-4423) 262144) (.box (-13615) (-4421) 262144) (.box (-13613) (-4423) 262144) (.box (-13613) (-4421) 262144)) (.box (-6807) (-2209) 131072) (.box (-6805) (-2211) 131072) (.box (-6805) (-2209) 131072)) (.split (.box (-6803) (-2215) 131072) (.box (-6803) (-2213) 131072) (.box (-6801) (-2215) 131072) (.box (-6801) (-2213) 131072)) (.split (.box (-6803) (-2211) 131072) (.box (-6803) (-2209) 131072) (.box (-6801) (-2211) 131072) (.box (-6801) (-2209) 131072))),by decide +kernel⟩

private theorem cover12d76 : Certified face12.2 face12.1 (-851) (-277) 16384 :=
  merge (-851) (-277) 16384 cover12p77 cover12d78 cover12p83 cover12p84

private theorem cover12p85 : Certified face12.2 face12.1 (-849) (-279) 16384 :=
  ⟨(.box (-849) (-279) 16384),by decide +kernel⟩

private theorem cover12p86 : Certified face12.2 face12.1 (-849) (-277) 16384 :=
  ⟨(.split (.box (-1699) (-555) 32768) (.split (.box (-3399) (-1107) 65536) (.split (.box (-6799) (-2211) 131072) (.box (-6799) (-2209) 131072) (.box (-6797) (-2211) 131072) (.box (-6797) (-2209) 131072)) (.box (-3397) (-1107) 65536) (.split (.box (-6795) (-2211) 131072) (.box (-6795) (-2209) 131072) (.box (-6793) (-2211) 131072) (.box (-6793) (-2209) 131072))) (.box (-1697) (-555) 32768) (.split (.box (-3395) (-1107) 65536) (.box (-3395) (-1105) 65536) (.box (-3393) (-1107) 65536) (.box (-3393) (-1105) 65536))),by decide +kernel⟩

private theorem cover12d74 : Certified face12.2 face12.1 (-425) (-139) 8192 :=
  merge (-425) (-139) 8192 cover12p75 cover12d76 cover12p85 cover12p86

private theorem cover12p87 : Certified face12.2 face12.1 (-425) (-137) 8192 :=
  ⟨(.split (.split (.split (.box (-3407) (-1103) 65536) (.box (-3407) (-1101) 65536) (.box (-3405) (-1103) 65536) (.box (-3405) (-1101) 65536)) (.box (-1703) (-549) 32768) (.split (.box (-3403) (-1103) 65536) (.box (-3403) (-1101) 65536) (.box (-3401) (-1103) 65536) (.box (-3401) (-1101) 65536)) (.box (-1701) (-549) 32768)) (.box (-851) (-273) 16384) (.split (.split (.split (.box (-6799) (-2207) 131072) (.box (-6799) (-2205) 131072) (.box (-6797) (-2207) 131072) (.box (-6797) (-2205) 131072)) (.box (-3399) (-1101) 65536) (.split (.box (-6795) (-2207) 131072) (.box (-6795) (-2205) 131072) (.box (-6793) (-2207) 131072) (.box (-6793) (-2205) 131072)) (.box (-3397) (-1101) 65536)) (.box (-1699) (-549) 32768) (.split (.box (-3395) (-1103) 65536) (.box (-3395) (-1101) 65536) (.box (-3393) (-1103) 65536) (.box (-3393) (-1101) 65536)) (.box (-1697) (-549) 32768)) (.box (-849) (-273) 16384)),by decide +kernel⟩

private theorem cover12d63 : Certified face12.2 face12.1 (-213) (-69) 4096 :=
  merge (-213) (-69) 4096 cover12d64 cover12p73 cover12d74 cover12p87

private theorem cover12d55 : Certified face12.2 face12.1 (-107) (-35) 2048 :=
  merge (-107) (-35) 2048 cover12p56 cover12d57 cover12p62 cover12d63

private theorem cover12p88 : Certified face12.2 face12.1 (-107) (-33) 2048 :=
  ⟨(.split (.box (-215) (-67) 4096) (.box (-215) (-65) 4096) (.split (.box (-427) (-135) 8192) (.box (-427) (-133) 8192) (.box (-425) (-135) 8192) (.box (-425) (-133) 8192)) (.box (-213) (-65) 4096)),by decide +kernel⟩

private theorem cover12p90 : Certified face12.2 face12.1 (-211) (-71) 4096 :=
  ⟨(.split (.box (-423) (-143) 8192) (.box (-423) (-141) 8192) (.box (-421) (-143) 8192) (.box (-421) (-141) 8192)),by decide +kernel⟩

private theorem cover12p92 : Certified face12.2 face12.1 (-423) (-139) 8192 :=
  ⟨(.split (.box (-847) (-279) 16384) (.split (.box (-1695) (-555) 32768) (.split (.box (-3391) (-1107) 65536) (.box (-3391) (-1105) 65536) (.box (-3389) (-1107) 65536) (.box (-3389) (-1105) 65536)) (.box (-1693) (-555) 32768) (.box (-1693) (-553) 32768)) (.box (-845) (-279) 16384) (.split (.box (-1691) (-555) 32768) (.box (-1691) (-553) 32768) (.box (-1689) (-555) 32768) (.box (-1689) (-553) 32768))),by decide +kernel⟩

private theorem cover12p93 : Certified face12.2 face12.1 (-423) (-137) 8192 :=
  ⟨(.split (.split (.split (.box (-3391) (-1103) 65536) (.box (-3391) (-1101) 65536) (.box (-3389) (-1103) 65536) (.box (-3389) (-1101) 65536)) (.box (-1695) (-549) 32768) (.box (-1693) (-551) 32768) (.box (-1693) (-549) 32768)) (.box (-847) (-273) 16384) (.split (.box (-1691) (-551) 32768) (.box (-1691) (-549) 32768) (.box (-1689) (-551) 32768) (.box (-1689) (-549) 32768)) (.box (-845) (-273) 16384)),by decide +kernel⟩

private theorem cover12p94 : Certified face12.2 face12.1 (-421) (-139) 8192 :=
  ⟨(.split (.box (-843) (-279) 16384) (.box (-843) (-277) 16384) (.box (-841) (-279) 16384) (.box (-841) (-277) 16384)),by decide +kernel⟩

private theorem cover12p95 : Certified face12.2 face12.1 (-421) (-137) 8192 :=
  ⟨(.split (.split (.box (-1687) (-551) 32768) (.box (-1687) (-549) 32768) (.box (-1685) (-551) 32768) (.box (-1685) (-549) 32768)) (.split (.box (-1687) (-547) 32768) (.box (-1687) (-545) 32768) (.box (-1685) (-547) 32768) (.box (-1685) (-545) 32768)) (.split (.box (-1683) (-551) 32768) (.box (-1683) (-549) 32768) (.box (-1681) (-551) 32768) (.box (-1681) (-549) 32768)) (.split (.box (-1683) (-547) 32768) (.box (-1683) (-545) 32768) (.box (-1681) (-547) 32768) (.box (-1681) (-545) 32768))),by decide +kernel⟩

private theorem cover12d91 : Certified face12.2 face12.1 (-211) (-69) 4096 :=
  merge (-211) (-69) 4096 cover12p92 cover12p93 cover12p94 cover12p95

private theorem cover12p96 : Certified face12.2 face12.1 (-209) (-71) 4096 :=
  ⟨(.box (-209) (-71) 4096),by decide +kernel⟩

private theorem cover12p97 : Certified face12.2 face12.1 (-209) (-69) 4096 :=
  ⟨(.split (.box (-419) (-139) 8192) (.split (.box (-839) (-275) 16384) (.box (-839) (-273) 16384) (.box (-837) (-275) 16384) (.box (-837) (-273) 16384)) (.box (-417) (-139) 8192) (.split (.box (-835) (-275) 16384) (.box (-835) (-273) 16384) (.box (-833) (-275) 16384) (.box (-833) (-273) 16384))),by decide +kernel⟩

private theorem cover12d89 : Certified face12.2 face12.1 (-105) (-35) 2048 :=
  merge (-105) (-35) 2048 cover12p90 cover12d91 cover12p96 cover12p97

private theorem cover12p98 : Certified face12.2 face12.1 (-105) (-33) 2048 :=
  ⟨(.split (.split (.box (-423) (-135) 8192) (.box (-423) (-133) 8192) (.box (-421) (-135) 8192) (.box (-421) (-133) 8192)) (.box (-211) (-65) 4096) (.split (.split (.box (-839) (-271) 16384) (.box (-839) (-269) 16384) (.box (-837) (-271) 16384) (.box (-837) (-269) 16384)) (.box (-419) (-133) 8192) (.split (.box (-835) (-271) 16384) (.box (-835) (-269) 16384) (.box (-833) (-271) 16384) (.box (-833) (-269) 16384)) (.box (-417) (-133) 8192)) (.box (-209) (-65) 4096)),by decide +kernel⟩

private theorem cover12d54 : Certified face12.2 face12.1 (-53) (-17) 1024 :=
  merge (-53) (-17) 1024 cover12d55 cover12p88 cover12d89 cover12p98

private theorem cover12d46 : Certified face12.2 face12.1 (-27) (-9) 512 :=
  merge (-27) (-9) 512 cover12p47 cover12d48 cover12p53 cover12d54

private theorem cover12p99 : Certified face12.2 face12.1 (-25) (-11) 512 :=
  ⟨(.split (.box (-51) (-23) 1024) (.box (-51) (-21) 1024) (.box (-49) (-23) 1024) (.box (-49) (-21) 1024)),by decide +kernel⟩

private theorem cover12p101 : Certified face12.2 face12.1 (-51) (-19) 1024 :=
  ⟨(.split (.box (-103) (-39) 2048) (.box (-103) (-37) 2048) (.box (-101) (-39) 2048) (.box (-101) (-37) 2048)),by decide +kernel⟩

private theorem cover12p103 : Certified face12.2 face12.1 (-103) (-35) 2048 :=
  ⟨(.split (.box (-207) (-71) 4096) (.split (.box (-415) (-139) 8192) (.split (.box (-831) (-275) 16384) (.box (-831) (-273) 16384) (.box (-829) (-275) 16384) (.box (-829) (-273) 16384)) (.box (-413) (-139) 8192) (.box (-413) (-137) 8192)) (.box (-205) (-71) 4096) (.split (.box (-411) (-139) 8192) (.box (-411) (-137) 8192) (.box (-409) (-139) 8192) (.box (-409) (-137) 8192))),by decide +kernel⟩

private theorem cover12p104 : Certified face12.2 face12.1 (-103) (-33) 2048 :=
  ⟨(.split (.split (.split (.box (-831) (-271) 16384) (.box (-831) (-269) 16384) (.box (-829) (-271) 16384) (.box (-829) (-269) 16384)) (.box (-415) (-133) 8192) (.box (-413) (-135) 8192) (.box (-413) (-133) 8192)) (.box (-207) (-65) 4096) (.split (.box (-411) (-135) 8192) (.box (-411) (-133) 8192) (.box (-409) (-135) 8192) (.box (-409) (-133) 8192)) (.box (-205) (-65) 4096)),by decide +kernel⟩

private theorem cover12p105 : Certified face12.2 face12.1 (-101) (-35) 2048 :=
  ⟨(.split (.box (-203) (-71) 4096) (.box (-203) (-69) 4096) (.box (-201) (-71) 4096) (.box (-201) (-69) 4096)),by decide +kernel⟩

private theorem cover12p106 : Certified face12.2 face12.1 (-101) (-33) 2048 :=
  ⟨(.split (.box (-203) (-67) 4096) (.box (-203) (-65) 4096) (.box (-201) (-67) 4096) (.box (-201) (-65) 4096)),by decide +kernel⟩

private theorem cover12d102 : Certified face12.2 face12.1 (-51) (-17) 1024 :=
  merge (-51) (-17) 1024 cover12p103 cover12p104 cover12p105 cover12p106

private theorem cover12p107 : Certified face12.2 face12.1 (-49) (-19) 1024 :=
  ⟨(.box (-49) (-19) 1024),by decide +kernel⟩

private theorem cover12p108 : Certified face12.2 face12.1 (-49) (-17) 1024 :=
  ⟨(.split (.split (.box (-199) (-71) 4096) (.box (-199) (-69) 4096) (.box (-197) (-71) 4096) (.box (-197) (-69) 4096)) (.split (.box (-199) (-67) 4096) (.box (-199) (-65) 4096) (.box (-197) (-67) 4096) (.box (-197) (-65) 4096)) (.box (-97) (-35) 2048) (.split (.box (-195) (-67) 4096) (.box (-195) (-65) 4096) (.box (-193) (-67) 4096) (.box (-193) (-65) 4096))),by decide +kernel⟩

private theorem cover12d100 : Certified face12.2 face12.1 (-25) (-9) 512 :=
  merge (-25) (-9) 512 cover12p101 cover12d102 cover12p107 cover12p108

private theorem cover12d44 : Certified face12.2 face12.1 (-13) (-5) 256 :=
  merge (-13) (-5) 256 cover12p45 cover12d46 cover12p99 cover12d100

private theorem cover12d36 : Certified face12.2 face12.1 (-7) (-3) 128 :=
  merge (-7) (-3) 128 cover12p37 cover12d38 cover12p43 cover12d44

private theorem cover12p110 : Certified face12.2 face12.1 (-15) (-3) 256 :=
  ⟨(.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.split (.box (-59) (-15) 1024) (.box (-59) (-13) 1024) (.box (-57) (-15) 1024) (.box (-57) (-13) 1024)) (.box (-29) (-5) 512)),by decide +kernel⟩

private theorem cover12p111 : Certified face12.2 face12.1 (-15) (-1) 256 :=
  ⟨(.box (-15) (-1) 256),by decide +kernel⟩

private theorem cover12p112 : Certified face12.2 face12.1 (-13) (-3) 256 :=
  ⟨(.split (.split (.box (-55) (-15) 1024) (.box (-55) (-13) 1024) (.split (.box (-107) (-31) 2048) (.box (-107) (-29) 2048) (.box (-105) (-31) 2048) (.box (-105) (-29) 2048)) (.box (-53) (-13) 1024)) (.box (-27) (-5) 512) (.split (.split (.box (-103) (-31) 2048) (.box (-103) (-29) 2048) (.box (-101) (-31) 2048) (.box (-101) (-29) 2048)) (.box (-51) (-13) 1024) (.split (.split (.box (-199) (-63) 4096) (.box (-199) (-61) 4096) (.box (-197) (-63) 4096) (.box (-197) (-61) 4096)) (.box (-99) (-29) 2048) (.split (.box (-195) (-63) 4096) (.box (-195) (-61) 4096) (.box (-193) (-63) 4096) (.box (-193) (-61) 4096)) (.box (-97) (-29) 2048)) (.box (-49) (-13) 1024)) (.box (-25) (-5) 512)),by decide +kernel⟩

private theorem cover12p113 : Certified face12.2 face12.1 (-13) (-1) 256 :=
  ⟨(.box (-13) (-1) 256),by decide +kernel⟩

private theorem cover12d109 : Certified face12.2 face12.1 (-7) (-1) 128 :=
  merge (-7) (-1) 128 cover12p110 cover12p111 cover12p112 cover12p113

private theorem cover12p115 : Certified face12.2 face12.1 (-11) (-7) 256 :=
  ⟨(.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)),by decide +kernel⟩

private theorem cover12p116 : Certified face12.2 face12.1 (-11) (-5) 256 :=
  ⟨(.split (.box (-23) (-11) 512) (.split (.box (-47) (-19) 1024) (.split (.box (-95) (-35) 2048) (.split (.box (-191) (-67) 4096) (.box (-191) (-65) 4096) (.box (-189) (-67) 4096) (.box (-189) (-65) 4096)) (.box (-93) (-35) 2048) (.split (.box (-187) (-67) 4096) (.box (-187) (-65) 4096) (.box (-185) (-67) 4096) (.box (-185) (-65) 4096))) (.box (-45) (-19) 1024) (.split (.box (-91) (-35) 2048) (.box (-91) (-33) 2048) (.box (-89) (-35) 2048) (.box (-89) (-33) 2048))) (.box (-21) (-11) 512) (.split (.box (-43) (-19) 1024) (.split (.box (-87) (-35) 2048) (.box (-87) (-33) 2048) (.box (-85) (-35) 2048) (.box (-85) (-33) 2048)) (.box (-41) (-19) 1024) (.box (-41) (-17) 1024))),by decide +kernel⟩

private theorem cover12p117 : Certified face12.2 face12.1 (-9) (-7) 256 :=
  ⟨(.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)),by decide +kernel⟩

private theorem cover12p118 : Certified face12.2 face12.1 (-9) (-5) 256 :=
  ⟨(.split (.box (-19) (-11) 512) (.split (.box (-39) (-19) 1024) (.box (-39) (-17) 1024) (.box (-37) (-19) 1024) (.box (-37) (-17) 1024)) (.box (-17) (-11) 512) (.split (.box (-35) (-19) 1024) (.box (-35) (-17) 1024) (.box (-33) (-19) 1024) (.box (-33) (-17) 1024))),by decide +kernel⟩

private theorem cover12d114 : Certified face12.2 face12.1 (-5) (-3) 128 :=
  merge (-5) (-3) 128 cover12p115 cover12p116 cover12p117 cover12p118

private theorem cover12p120 : Certified face12.2 face12.1 (-11) (-3) 256 :=
  ⟨(.split (.split (.split (.split (.box (-191) (-63) 4096) (.box (-191) (-61) 4096) (.box (-189) (-63) 4096) (.box (-189) (-61) 4096)) (.box (-95) (-29) 2048) (.box (-93) (-31) 2048) (.box (-93) (-29) 2048)) (.box (-47) (-13) 1024) (.split (.box (-91) (-31) 2048) (.box (-91) (-29) 2048) (.box (-89) (-31) 2048) (.box (-89) (-29) 2048)) (.box (-45) (-13) 1024)) (.box (-23) (-5) 512) (.split (.split (.box (-87) (-31) 2048) (.box (-87) (-29) 2048) (.box (-85) (-31) 2048) (.box (-85) (-29) 2048)) (.box (-43) (-13) 1024) (.split (.box (-83) (-31) 2048) (.box (-83) (-29) 2048) (.box (-81) (-31) 2048) (.box (-81) (-29) 2048)) (.split (.box (-83) (-27) 2048) (.box (-83) (-25) 2048) (.box (-81) (-27) 2048) (.box (-81) (-25) 2048))) (.box (-21) (-5) 512)),by decide +kernel⟩

private theorem cover12p121 : Certified face12.2 face12.1 (-11) (-1) 256 :=
  ⟨(.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)),by decide +kernel⟩

private theorem cover12p122 : Certified face12.2 face12.1 (-9) (-3) 256 :=
  ⟨(.split (.split (.split (.box (-79) (-31) 2048) (.box (-79) (-29) 2048) (.box (-77) (-31) 2048) (.box (-77) (-29) 2048)) (.box (-39) (-13) 1024) (.split (.box (-75) (-31) 2048) (.box (-75) (-29) 2048) (.box (-73) (-31) 2048) (.box (-73) (-29) 2048)) (.box (-37) (-13) 1024)) (.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.box (-37) (-11) 1024) (.box (-37) (-9) 1024)) (.split (.split (.box (-71) (-31) 2048) (.box (-71) (-29) 2048) (.box (-69) (-31) 2048) (.box (-69) (-29) 2048)) (.box (-35) (-13) 1024) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)) (.split (.box (-35) (-11) 1024) (.box (-35) (-9) 1024) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))),by decide +kernel⟩

private theorem cover12p123 : Certified face12.2 face12.1 (-9) (-1) 256 :=
  ⟨(.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover12d119 : Certified face12.2 face12.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover12p120 cover12p121 cover12p122 cover12p123

private theorem cover12d35 : Certified face12.2 face12.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover12d36 cover12d109 cover12d114 cover12d119

private theorem cover12p124 : Certified face12.2 face12.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover12p126 : Certified face12.2 face12.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.split (.box (-31) (-19) 1024) (.box (-31) (-17) 1024) (.box (-29) (-19) 1024) (.box (-29) (-17) 1024)) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover12p128 : Certified face12.2 face12.1 (-7) (-3) 256 :=
  ⟨(.split (.split (.box (-31) (-15) 1024) (.split (.box (-63) (-27) 2048) (.box (-63) (-25) 2048) (.box (-61) (-27) 2048) (.box (-61) (-25) 2048)) (.box (-29) (-15) 1024) (.split (.box (-59) (-27) 2048) (.box (-59) (-25) 2048) (.box (-57) (-27) 2048) (.box (-57) (-25) 2048))) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.split (.box (-55) (-27) 2048) (.box (-55) (-25) 2048) (.box (-53) (-27) 2048) (.box (-53) (-25) 2048)) (.box (-25) (-15) 1024) (.split (.box (-51) (-27) 2048) (.box (-51) (-25) 2048) (.box (-49) (-27) 2048) (.box (-49) (-25) 2048))) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.split (.box (-51) (-23) 2048) (.box (-51) (-21) 2048) (.box (-49) (-23) 2048) (.box (-49) (-21) 2048)) (.box (-25) (-9) 1024))),by decide +kernel⟩

private theorem cover12p129 : Certified face12.2 face12.1 (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.box (-13) (-3) 512) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover12p131 : Certified face12.2 face12.1 (-11) (-7) 512 :=
  ⟨(.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)),by decide +kernel⟩

private theorem cover12p132 : Certified face12.2 face12.1 (-11) (-5) 512 :=
  ⟨(.split (.split (.box (-47) (-23) 2048) (.box (-47) (-21) 2048) (.box (-45) (-23) 2048) (.box (-45) (-21) 2048)) (.split (.box (-47) (-19) 2048) (.box (-47) (-17) 2048) (.box (-45) (-19) 2048) (.box (-45) (-17) 2048)) (.split (.box (-43) (-23) 2048) (.box (-43) (-21) 2048) (.box (-41) (-23) 2048) (.box (-41) (-21) 2048)) (.split (.box (-43) (-19) 2048) (.box (-43) (-17) 2048) (.box (-41) (-19) 2048) (.box (-41) (-17) 2048))),by decide +kernel⟩

private theorem cover12p133 : Certified face12.2 face12.1 (-9) (-7) 512 :=
  ⟨(.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)),by decide +kernel⟩

private theorem cover12p134 : Certified face12.2 face12.1 (-9) (-5) 512 :=
  ⟨(.split (.split (.box (-39) (-23) 2048) (.box (-39) (-21) 2048) (.box (-37) (-23) 2048) (.box (-37) (-21) 2048)) (.split (.box (-39) (-19) 2048) (.box (-39) (-17) 2048) (.split (.box (-75) (-39) 4096) (.box (-75) (-37) 4096) (.box (-73) (-39) 4096) (.box (-73) (-37) 4096)) (.box (-37) (-17) 2048)) (.split (.box (-35) (-23) 2048) (.box (-35) (-21) 2048) (.box (-33) (-23) 2048) (.box (-33) (-21) 2048)) (.split (.split (.box (-71) (-39) 4096) (.box (-71) (-37) 4096) (.box (-69) (-39) 4096) (.box (-69) (-37) 4096)) (.split (.box (-71) (-35) 4096) (.box (-71) (-33) 4096) (.box (-69) (-35) 4096) (.box (-69) (-33) 4096)) (.split (.box (-67) (-39) 4096) (.box (-67) (-37) 4096) (.box (-65) (-39) 4096) (.box (-65) (-37) 4096)) (.box (-33) (-17) 2048))),by decide +kernel⟩

private theorem cover12d130 : Certified face12.2 face12.1 (-5) (-3) 256 :=
  merge (-5) (-3) 256 cover12p131 cover12p132 cover12p133 cover12p134

private theorem cover12p135 : Certified face12.2 face12.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.split (.box (-39) (-15) 2048) (.box (-39) (-13) 2048) (.box (-37) (-15) 2048) (.box (-37) (-13) 2048)) (.box (-19) (-5) 1024) (.split (.box (-35) (-15) 2048) (.box (-35) (-13) 2048) (.box (-33) (-15) 2048) (.box (-33) (-13) 2048)) (.box (-17) (-5) 1024)) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem cover12d127 : Certified face12.2 face12.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover12p128 cover12p129 cover12d130 cover12p135

private theorem cover12p136 : Certified face12.2 face12.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover12p138 : Certified face12.2 face12.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.split (.box (-31) (-19) 2048) (.split (.box (-63) (-35) 4096) (.box (-63) (-33) 4096) (.box (-61) (-35) 4096) (.box (-61) (-33) 4096)) (.box (-29) (-19) 2048) (.split (.box (-59) (-35) 4096) (.box (-59) (-33) 4096) (.box (-57) (-35) 4096) (.box (-57) (-33) 4096))) (.box (-13) (-11) 1024) (.split (.box (-27) (-19) 2048) (.box (-27) (-17) 2048) (.box (-25) (-19) 2048) (.box (-25) (-17) 2048))) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover12p140 : Certified face12.2 face12.1 (-7) (-3) 512 :=
  ⟨(.split (.split (.split (.box (-63) (-31) 4096) (.box (-63) (-29) 4096) (.box (-61) (-31) 4096) (.box (-61) (-29) 4096)) (.box (-31) (-13) 2048) (.split (.box (-59) (-31) 4096) (.box (-59) (-29) 4096) (.box (-57) (-31) 4096) (.box (-57) (-29) 4096)) (.box (-29) (-13) 2048)) (.box (-15) (-5) 1024) (.split (.box (-27) (-15) 2048) (.box (-27) (-13) 2048) (.box (-25) (-15) 2048) (.box (-25) (-13) 2048)) (.split (.box (-27) (-11) 2048) (.box (-27) (-9) 2048) (.box (-25) (-11) 2048) (.box (-25) (-9) 2048))),by decide +kernel⟩

private theorem cover12p141 : Certified face12.2 face12.1 (-7) (-1) 512 :=
  ⟨(.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)),by decide +kernel⟩

private theorem cover12p142 : Certified face12.2 face12.1 (-5) (-3) 512 :=
  ⟨(.split (.split (.box (-23) (-15) 2048) (.box (-23) (-13) 2048) (.box (-21) (-15) 2048) (.box (-21) (-13) 2048)) (.split (.box (-23) (-11) 2048) (.box (-23) (-9) 2048) (.box (-21) (-11) 2048) (.box (-21) (-9) 2048)) (.split (.box (-19) (-15) 2048) (.box (-19) (-13) 2048) (.box (-17) (-15) 2048) (.box (-17) (-13) 2048)) (.split (.box (-19) (-11) 2048) (.box (-19) (-9) 2048) (.box (-17) (-11) 2048) (.box (-17) (-9) 2048))),by decide +kernel⟩

private theorem cover12p143 : Certified face12.2 face12.1 (-5) (-1) 512 :=
  ⟨(.split (.split (.box (-23) (-7) 2048) (.box (-23) (-5) 2048) (.box (-21) (-7) 2048) (.box (-21) (-5) 2048)) (.box (-11) (-1) 1024) (.split (.box (-19) (-7) 2048) (.box (-19) (-5) 2048) (.box (-17) (-7) 2048) (.box (-17) (-5) 2048)) (.split (.box (-19) (-3) 2048) (.box (-19) (-1) 2048) (.box (-17) (-3) 2048) (.box (-17) (-1) 2048))),by decide +kernel⟩

private theorem cover12d139 : Certified face12.2 face12.1 (-3) (-1) 256 :=
  merge (-3) (-1) 256 cover12p140 cover12p141 cover12p142 cover12p143

private theorem cover12p144 : Certified face12.2 face12.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover12p146 : Certified face12.2 face12.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.split (.box (-15) (-11) 2048) (.box (-15) (-9) 2048) (.box (-13) (-11) 2048) (.box (-13) (-9) 2048)) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover12p148 : Certified face12.2 face12.1 (-7) (-3) 1024 :=
  ⟨(.split (.split (.box (-31) (-15) 4096) (.box (-31) (-13) 4096) (.box (-29) (-15) 4096) (.box (-29) (-13) 4096)) (.split (.box (-31) (-11) 4096) (.box (-31) (-9) 4096) (.box (-29) (-11) 4096) (.box (-29) (-9) 4096)) (.split (.box (-27) (-15) 4096) (.box (-27) (-13) 4096) (.box (-25) (-15) 4096) (.box (-25) (-13) 4096)) (.split (.box (-27) (-11) 4096) (.box (-27) (-9) 4096) (.box (-25) (-11) 4096) (.box (-25) (-9) 4096))),by decide +kernel⟩

private theorem cover12p149 : Certified face12.2 face12.1 (-7) (-1) 1024 :=
  ⟨(.split (.box (-15) (-3) 2048) (.box (-15) (-1) 2048) (.split (.box (-27) (-7) 4096) (.box (-27) (-5) 4096) (.box (-25) (-7) 4096) (.box (-25) (-5) 4096)) (.box (-13) (-1) 2048)),by decide +kernel⟩

private theorem cover12p151 : Certified face12.2 face12.1 (-11) (-7) 2048 :=
  ⟨(.split (.box (-23) (-15) 4096) (.box (-23) (-13) 4096) (.box (-21) (-15) 4096) (.box (-21) (-13) 4096)),by decide +kernel⟩

private theorem cover12p152 : Certified face12.2 face12.1 (-11) (-5) 2048 :=
  ⟨(.split (.split (.box (-47) (-23) 8192) (.box (-47) (-21) 8192) (.box (-45) (-23) 8192) (.box (-45) (-21) 8192)) (.split (.box (-47) (-19) 8192) (.box (-47) (-17) 8192) (.box (-45) (-19) 8192) (.box (-45) (-17) 8192)) (.split (.box (-43) (-23) 8192) (.box (-43) (-21) 8192) (.box (-41) (-23) 8192) (.box (-41) (-21) 8192)) (.split (.box (-43) (-19) 8192) (.box (-43) (-17) 8192) (.box (-41) (-19) 8192) (.box (-41) (-17) 8192))),by decide +kernel⟩

private theorem cover12p153 : Certified face12.2 face12.1 (-9) (-7) 2048 :=
  ⟨(.box (-9) (-7) 2048),by decide +kernel⟩

private theorem cover12p154 : Certified face12.2 face12.1 (-9) (-5) 2048 :=
  ⟨(.split (.box (-19) (-11) 4096) (.split (.box (-39) (-19) 8192) (.split (.box (-79) (-35) 16384) (.box (-79) (-33) 16384) (.box (-77) (-35) 16384) (.box (-77) (-33) 16384)) (.box (-37) (-19) 8192) (.split (.box (-75) (-35) 16384) (.split (.box (-151) (-67) 32768) (.box (-151) (-65) 32768) (.box (-149) (-67) 32768) (.box (-149) (-65) 32768)) (.box (-73) (-35) 16384) (.box (-73) (-33) 16384))) (.box (-17) (-11) 4096) (.split (.box (-35) (-19) 8192) (.split (.box (-71) (-35) 16384) (.box (-71) (-33) 16384) (.box (-69) (-35) 16384) (.box (-69) (-33) 16384)) (.box (-33) (-19) 8192) (.box (-33) (-17) 8192))),by decide +kernel⟩

private theorem cover12d150 : Certified face12.2 face12.1 (-5) (-3) 1024 :=
  merge (-5) (-3) 1024 cover12p151 cover12p152 cover12p153 cover12p154

private theorem cover12p156 : Certified face12.2 face12.1 (-11) (-3) 2048 :=
  ⟨(.split (.box (-23) (-7) 4096) (.box (-23) (-5) 4096) (.split (.box (-43) (-15) 8192) (.box (-43) (-13) 8192) (.box (-41) (-15) 8192) (.box (-41) (-13) 8192)) (.box (-21) (-5) 4096)),by decide +kernel⟩

private theorem cover12p157 : Certified face12.2 face12.1 (-11) (-1) 2048 :=
  ⟨(.split (.box (-23) (-3) 4096) (.box (-23) (-1) 4096) (.box (-21) (-3) 4096) (.box (-21) (-1) 4096)),by decide +kernel⟩

private theorem cover12p159 : Certified face12.2 face12.1 (-19) (-7) 4096 :=
  ⟨(.split (.split (.box (-79) (-31) 16384) (.box (-79) (-29) 16384) (.box (-77) (-31) 16384) (.box (-77) (-29) 16384)) (.box (-39) (-13) 8192) (.split (.split (.box (-151) (-63) 32768) (.box (-151) (-61) 32768) (.box (-149) (-63) 32768) (.box (-149) (-61) 32768)) (.box (-75) (-29) 16384) (.split (.split (.box (-295) (-127) 65536) (.box (-295) (-125) 65536) (.box (-293) (-127) 65536) (.box (-293) (-125) 65536)) (.box (-147) (-61) 32768) (.box (-145) (-63) 32768) (.split (.box (-291) (-123) 65536) (.box (-291) (-121) 65536) (.box (-289) (-123) 65536) (.box (-289) (-121) 65536))) (.split (.box (-147) (-59) 32768) (.box (-147) (-57) 32768) (.box (-145) (-59) 32768) (.box (-145) (-57) 32768))) (.split (.box (-75) (-27) 16384) (.box (-75) (-25) 16384) (.box (-73) (-27) 16384) (.box (-73) (-25) 16384))),by decide +kernel⟩

private theorem cover12p160 : Certified face12.2 face12.1 (-19) (-5) 4096 :=
  ⟨(.split (.box (-39) (-11) 8192) (.box (-39) (-9) 8192) (.box (-37) (-11) 8192) (.box (-37) (-9) 8192)),by decide +kernel⟩

private theorem cover12p161 : Certified face12.2 face12.1 (-17) (-7) 4096 :=
  ⟨(.split (.split (.split (.box (-143) (-63) 32768) (.box (-143) (-61) 32768) (.box (-141) (-63) 32768) (.box (-141) (-61) 32768)) (.split (.box (-143) (-59) 32768) (.box (-143) (-57) 32768) (.box (-141) (-59) 32768) (.box (-141) (-57) 32768)) (.box (-69) (-31) 16384) (.box (-69) (-29) 16384)) (.split (.box (-71) (-27) 16384) (.box (-71) (-25) 16384) (.box (-69) (-27) 16384) (.box (-69) (-25) 16384)) (.box (-33) (-15) 8192) (.split (.box (-67) (-27) 16384) (.box (-67) (-25) 16384) (.box (-65) (-27) 16384) (.box (-65) (-25) 16384))),by decide +kernel⟩

private theorem cover12p162 : Certified face12.2 face12.1 (-17) (-5) 4096 :=
  ⟨(.split (.box (-35) (-11) 8192) (.box (-35) (-9) 8192) (.box (-33) (-11) 8192) (.box (-33) (-9) 8192)),by decide +kernel⟩

private theorem cover12d158 : Certified face12.2 face12.1 (-9) (-3) 2048 :=
  merge (-9) (-3) 2048 cover12p159 cover12p160 cover12p161 cover12p162

private theorem cover12p163 : Certified face12.2 face12.1 (-9) (-1) 2048 :=
  ⟨(.split (.box (-19) (-3) 4096) (.box (-19) (-1) 4096) (.box (-17) (-3) 4096) (.box (-17) (-1) 4096)),by decide +kernel⟩

private theorem cover12d155 : Certified face12.2 face12.1 (-5) (-1) 1024 :=
  merge (-5) (-1) 1024 cover12p156 cover12p157 cover12d158 cover12p163

private theorem cover12d147 : Certified face12.2 face12.1 (-3) (-1) 512 :=
  merge (-3) (-1) 512 cover12p148 cover12p149 cover12d150 cover12d155

private theorem cover12p164 : Certified face12.2 face12.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover12p166 : Certified face12.2 face12.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover12p167 : Certified face12.2 face12.1 (-3) (-1) 1024 :=
  ⟨(.split (.split (.split (.box (-31) (-15) 8192) (.box (-31) (-13) 8192) (.box (-29) (-15) 8192) (.box (-29) (-13) 8192)) (.split (.box (-31) (-11) 8192) (.box (-31) (-9) 8192) (.box (-29) (-11) 8192) (.box (-29) (-9) 8192)) (.box (-13) (-7) 4096) (.box (-13) (-5) 4096)) (.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)) (.split (.box (-11) (-7) 4096) (.box (-11) (-5) 4096) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)) (.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.box (-9) (-3) 4096) (.box (-9) (-1) 4096))),by decide +kernel⟩

private theorem cover12p168 : Certified face12.2 face12.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover12p169 : Certified face12.2 face12.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover12d165 : Certified face12.2 face12.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover12p166 cover12p167 cover12p168 cover12p169

private theorem cover12d145 : Certified face12.2 face12.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover12p146 cover12d147 cover12p164 cover12d165

private theorem cover12d137 : Certified face12.2 face12.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover12p138 cover12d139 cover12p144 cover12d145

private theorem cover12d125 : Certified face12.2 face12.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover12p126 cover12d127 cover12p136 cover12d137

private theorem cover12d33 : Certified face12.2 face12.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover12p34 cover12d35 cover12p124 cover12d125

private theorem cover12d17 : Certified face12.2 face12.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover12p18 cover12d19 cover12p32 cover12d33

private theorem cover12d9 : Certified face12.2 face12.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover12p10 cover12d11 cover12p16 cover12d17

private theorem cover12d5 : Certified face12.2 face12.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover12p6 cover12p7 cover12p8 cover12d9

private theorem cover12d1 : Certified face12.2 face12.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover12p2 cover12p3 cover12p4 cover12d5

private theorem cover12p171 : Certified face12.2 face12.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover12p172 : Certified face12.2 face12.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover12p174 : Certified face12.2 face12.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.box (-9) 1 32) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover12p175 : Certified face12.2 face12.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover12p177 : Certified face12.2 face12.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover12p178 : Certified face12.2 face12.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover12p180 : Certified face12.2 face12.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover12p181 : Certified face12.2 face12.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover12p183 : Certified face12.2 face12.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.split (.box (-31) 13 512) (.box (-31) 15 512) (.box (-29) 13 512) (.box (-29) 15 512)) (.box (-13) 5 256) (.split (.box (-27) 13 512) (.box (-27) 15 512) (.box (-25) 13 512) (.box (-25) 15 512))) (.split (.box (-11) 1 256) (.box (-11) 3 256) (.box (-9) 1 256) (.box (-9) 3 256)) (.split (.box (-11) 5 256) (.split (.box (-23) 13 512) (.box (-23) 15 512) (.box (-21) 13 512) (.box (-21) 15 512)) (.box (-9) 5 256) (.split (.box (-19) 13 512) (.box (-19) 15 512) (.box (-17) 13 512) (.box (-17) 15 512)))),by decide +kernel⟩

private theorem cover12p184 : Certified face12.2 face12.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover12p186 : Certified face12.2 face12.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.box (-7) 3 256) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512))),by decide +kernel⟩

private theorem cover12p187 : Certified face12.2 face12.1 (-3) 3 128 :=
  ⟨(.split (.box (-7) 5 256) (.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.box (-5) 7 256)),by decide +kernel⟩

private theorem cover12p189 : Certified face12.2 face12.1 (-3) 1 256 :=
  ⟨(.split (.split (.box (-15) 1 1024) (.box (-15) 3 1024) (.box (-13) 1 1024) (.box (-13) 3 1024)) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover12p190 : Certified face12.2 face12.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.split (.box (-11) 9 1024) (.box (-11) 11 1024) (.box (-9) 9 1024) (.box (-9) 11 1024)) (.split (.box (-11) 13 1024) (.box (-11) 15 1024) (.box (-9) 13 1024) (.box (-9) 15 1024))),by decide +kernel⟩

private theorem cover12p192 : Certified face12.2 face12.1 (-3) 1 512 :=
  ⟨(.split (.split (.box (-15) 1 2048) (.box (-15) 3 2048) (.box (-13) 1 2048) (.box (-13) 3 2048)) (.box (-7) 3 1024) (.split (.box (-11) 1 2048) (.box (-11) 3 2048) (.split (.box (-19) 1 4096) (.box (-19) 3 4096) (.box (-17) 1 4096) (.box (-17) 3 4096)) (.box (-9) 3 2048)) (.split (.box (-11) 5 2048) (.box (-11) 7 2048) (.box (-9) 5 2048) (.box (-9) 7 2048))),by decide +kernel⟩

private theorem cover12p193 : Certified face12.2 face12.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.split (.box (-11) 9 2048) (.box (-11) 11 2048) (.box (-9) 9 2048) (.box (-9) 11 2048)) (.split (.box (-11) 13 2048) (.box (-11) 15 2048) (.box (-9) 13 2048) (.box (-9) 15 2048))),by decide +kernel⟩

private theorem cover12p195 : Certified face12.2 face12.1 (-3) 1 1024 :=
  ⟨(.split (.split (.box (-15) 1 4096) (.box (-15) 3 4096) (.box (-13) 1 4096) (.box (-13) 3 4096)) (.split (.box (-15) 5 4096) (.box (-15) 7 4096) (.box (-13) 5 4096) (.box (-13) 7 4096)) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.split (.box (-11) 5 4096) (.box (-11) 7 4096) (.box (-9) 5 4096) (.box (-9) 7 4096))),by decide +kernel⟩

private theorem cover12p196 : Certified face12.2 face12.1 (-3) 3 1024 :=
  ⟨(.split (.split (.box (-15) 9 4096) (.box (-15) 11 4096) (.box (-13) 9 4096) (.box (-13) 11 4096)) (.box (-7) 7 2048) (.split (.box (-11) 9 4096) (.box (-11) 11 4096) (.box (-9) 9 4096) (.box (-9) 11 4096)) (.split (.box (-11) 13 4096) (.box (-11) 15 4096) (.box (-9) 13 4096) (.box (-9) 15 4096))),by decide +kernel⟩

private theorem cover12p197 : Certified face12.2 face12.1 (-1) 1 1024 :=
  ⟨(.split (.split (.box (-7) 1 4096) (.box (-7) 3 4096) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.box (-5) 5 4096) (.box (-5) 7 4096)) (.box (-1) 1 2048) (.split (.box (-3) 5 4096) (.box (-3) 7 4096) (.box (-1) 5 4096) (.box (-1) 7 4096))),by decide +kernel⟩

private theorem cover12p198 : Certified face12.2 face12.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.split (.box (-7) 13 4096) (.box (-7) 15 4096) (.box (-5) 13 4096) (.box (-5) 15 4096)) (.split (.box (-3) 9 4096) (.box (-3) 11 4096) (.box (-1) 9 4096) (.box (-1) 11 4096)) (.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.box (-1) 13 4096) (.box (-1) 15 4096))),by decide +kernel⟩

private theorem cover12d194 : Certified face12.2 face12.1 (-1) 1 512 :=
  merge (-1) 1 512 cover12p195 cover12p196 cover12p197 cover12p198

private theorem cover12p199 : Certified face12.2 face12.1 (-1) 3 512 :=
  ⟨(.split (.split (.box (-7) 9 2048) (.box (-7) 11 2048) (.box (-5) 9 2048) (.box (-5) 11 2048)) (.split (.box (-7) 13 2048) (.box (-7) 15 2048) (.box (-5) 13 2048) (.box (-5) 15 2048)) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.box (-1) 9 2048) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover12d191 : Certified face12.2 face12.1 (-1) 1 256 :=
  merge (-1) 1 256 cover12p192 cover12p193 cover12d194 cover12p199

private theorem cover12p200 : Certified face12.2 face12.1 (-1) 3 256 :=
  ⟨(.split (.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.split (.box (-11) 17 2048) (.box (-11) 19 2048) (.box (-9) 17 2048) (.box (-9) 19 2048)) (.box (-5) 11 1024)) (.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)) (.split (.split (.box (-7) 17 2048) (.box (-7) 19 2048) (.box (-5) 17 2048) (.box (-5) 19 2048)) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.split (.box (-3) 21 2048) (.box (-3) 23 2048) (.box (-1) 21 2048) (.box (-1) 23 2048))) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.split (.box (-3) 25 2048) (.box (-3) 27 2048) (.box (-1) 25 2048) (.box (-1) 27 2048)) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover12d188 : Certified face12.2 face12.1 (-1) 1 128 :=
  merge (-1) 1 128 cover12p189 cover12p190 cover12d191 cover12p200

private theorem cover12p202 : Certified face12.2 face12.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover12p203 : Certified face12.2 face12.1 (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem cover12p204 : Certified face12.2 face12.1 (-1) 5 256 :=
  ⟨(.split (.split (.box (-7) 17 1024) (.box (-7) 19 1024) (.box (-5) 17 1024) (.box (-5) 19 1024)) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.box (-1) 21 1024) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover12p205 : Certified face12.2 face12.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.split (.box (-3) 49 2048) (.box (-3) 51 2048) (.box (-1) 49 2048) (.box (-1) 51 2048)) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover12d201 : Certified face12.2 face12.1 (-1) 3 128 :=
  merge (-1) 3 128 cover12p202 cover12p203 cover12p204 cover12p205

private theorem cover12d185 : Certified face12.2 face12.1 (-1) 1 64 :=
  merge (-1) 1 64 cover12p186 cover12p187 cover12d188 cover12d201

private theorem cover12p206 : Certified face12.2 face12.1 (-1) 3 64 :=
  ⟨(.split (.split (.box (-7) 9 256) (.box (-7) 11 256) (.box (-5) 9 256) (.box (-5) 11 256)) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover12d182 : Certified face12.2 face12.1 (-1) 1 32 :=
  merge (-1) 1 32 cover12p183 cover12p184 cover12d185 cover12p206

private theorem cover12p207 : Certified face12.2 face12.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover12d179 : Certified face12.2 face12.1 (-1) 1 16 :=
  merge (-1) 1 16 cover12p180 cover12p181 cover12d182 cover12p207

private theorem cover12p208 : Certified face12.2 face12.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover12d176 : Certified face12.2 face12.1 (-1) 1 8 :=
  merge (-1) 1 8 cover12p177 cover12p178 cover12d179 cover12p208

private theorem cover12p209 : Certified face12.2 face12.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover12d173 : Certified face12.2 face12.1 (-1) 1 4 :=
  merge (-1) 1 4 cover12p174 cover12p175 cover12d176 cover12p209

private theorem cover12p210 : Certified face12.2 face12.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover12d170 : Certified face12.2 face12.1 (-1) 1 2 :=
  merge (-1) 1 2 cover12p171 cover12p172 cover12d173 cover12p210

private theorem cover12p212 : Certified face12.2 face12.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover12p214 : Certified face12.2 face12.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover12p216 : Certified face12.2 face12.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover12p218 : Certified face12.2 face12.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover12p219 : Certified face12.2 face12.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover12p220 : Certified face12.2 face12.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover12p221 : Certified face12.2 face12.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover12d217 : Certified face12.2 face12.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover12p218 cover12p219 cover12p220 cover12p221

private theorem cover12p222 : Certified face12.2 face12.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover12p223 : Certified face12.2 face12.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover12d215 : Certified face12.2 face12.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover12p216 cover12d217 cover12p222 cover12p223

private theorem cover12p224 : Certified face12.2 face12.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover12p225 : Certified face12.2 face12.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover12d213 : Certified face12.2 face12.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover12p214 cover12d215 cover12p224 cover12p225

private theorem cover12p226 : Certified face12.2 face12.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover12p227 : Certified face12.2 face12.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover12d211 : Certified face12.2 face12.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover12p212 cover12d213 cover12p226 cover12p227

private theorem cover12p236 : Certified face12.2 face12.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.box 1 5 2048) (.box 1 7 2048) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover12p237 : Certified face12.2 face12.1 1 3 512 :=
  ⟨(.split (.split (.box 1 9 2048) (.box 1 11 2048) (.box 3 9 2048) (.box 3 11 2048)) (.split (.box 1 13 2048) (.box 1 15 2048) (.box 3 13 2048) (.box 3 15 2048)) (.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)) (.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048))),by decide +kernel⟩

private theorem cover12p238 : Certified face12.2 face12.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover12p239 : Certified face12.2 face12.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover12d235 : Certified face12.2 face12.1 1 1 256 :=
  merge 1 1 256 cover12p236 cover12p237 cover12p238 cover12p239

private theorem cover12p241 : Certified face12.2 face12.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)) (.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover12p242 : Certified face12.2 face12.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover12p243 : Certified face12.2 face12.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover12p244 : Certified face12.2 face12.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover12d240 : Certified face12.2 face12.1 1 3 256 :=
  merge 1 3 256 cover12p241 cover12p242 cover12p243 cover12p244

private theorem cover12p245 : Certified face12.2 face12.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover12p246 : Certified face12.2 face12.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover12d234 : Certified face12.2 face12.1 1 1 128 :=
  merge 1 1 128 cover12d235 cover12d240 cover12p245 cover12p246

private theorem cover12p249 : Certified face12.2 face12.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover12p250 : Certified face12.2 face12.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover12p251 : Certified face12.2 face12.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover12p252 : Certified face12.2 face12.1 3 11 512 :=
  ⟨(.split (.box 5 21 1024) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover12d248 : Certified face12.2 face12.1 1 5 256 :=
  merge 1 5 256 cover12p249 cover12p250 cover12p251 cover12p252

private theorem cover12p254 : Certified face12.2 face12.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover12p255 : Certified face12.2 face12.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover12p256 : Certified face12.2 face12.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover12p257 : Certified face12.2 face12.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover12d253 : Certified face12.2 face12.1 1 7 256 :=
  merge 1 7 256 cover12p254 cover12p255 cover12p256 cover12p257

private theorem cover12p258 : Certified face12.2 face12.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover12p259 : Certified face12.2 face12.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover12d247 : Certified face12.2 face12.1 1 3 128 :=
  merge 1 3 128 cover12d248 cover12d253 cover12p258 cover12p259

private theorem cover12p260 : Certified face12.2 face12.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover12p261 : Certified face12.2 face12.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover12d233 : Certified face12.2 face12.1 1 1 64 :=
  merge 1 1 64 cover12d234 cover12d247 cover12p260 cover12p261

private theorem cover12p262 : Certified face12.2 face12.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover12p263 : Certified face12.2 face12.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover12p264 : Certified face12.2 face12.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover12d232 : Certified face12.2 face12.1 1 1 32 :=
  merge 1 1 32 cover12d233 cover12p262 cover12p263 cover12p264

private theorem cover12p265 : Certified face12.2 face12.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover12p266 : Certified face12.2 face12.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover12p267 : Certified face12.2 face12.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover12d231 : Certified face12.2 face12.1 1 1 16 :=
  merge 1 1 16 cover12d232 cover12p265 cover12p266 cover12p267

private theorem cover12p268 : Certified face12.2 face12.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover12p269 : Certified face12.2 face12.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover12p270 : Certified face12.2 face12.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover12d230 : Certified face12.2 face12.1 1 1 8 :=
  merge 1 1 8 cover12d231 cover12p268 cover12p269 cover12p270

private theorem cover12p271 : Certified face12.2 face12.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover12p272 : Certified face12.2 face12.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover12p273 : Certified face12.2 face12.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover12d229 : Certified face12.2 face12.1 1 1 4 :=
  merge 1 1 4 cover12d230 cover12p271 cover12p272 cover12p273

private theorem cover12p274 : Certified face12.2 face12.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover12p275 : Certified face12.2 face12.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover12p276 : Certified face12.2 face12.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover12d228 : Certified face12.2 face12.1 1 1 2 :=
  merge 1 1 2 cover12d229 cover12p274 cover12p275 cover12p276

private theorem cover12d0 : Certified face12.2 face12.1 0 0 1 :=
  merge 0 0 1 cover12d1 cover12d170 cover12d211 cover12d228

theorem cover12 : Certified face12.2 face12.1 0 0 1 := cover12d0

end Page.Affine.Box
