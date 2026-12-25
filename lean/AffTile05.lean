module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover05p2 : Certified face05.2 face05.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover05p3 : Certified face05.2 face05.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover05p4 : Certified face05.2 face05.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover05p6 : Certified face05.2 face05.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover05p7 : Certified face05.2 face05.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover05p8 : Certified face05.2 face05.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.split (.box (-15) (-19) 64) (.box (-15) (-17) 64) (.box (-13) (-19) 64) (.box (-13) (-17) 64)) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover05p10 : Certified face05.2 face05.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover05p12 : Certified face05.2 face05.1 (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.split (.box (-27) (-15) 128) (.box (-27) (-13) 128) (.box (-25) (-15) 128) (.box (-25) (-13) 128)) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover05p13 : Certified face05.2 face05.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.box (-13) (-1) 64)),by decide +kernel⟩

private theorem cover05p14 : Certified face05.2 face05.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover05p15 : Certified face05.2 face05.1 (-5) (-1) 32 :=
  ⟨(.split (.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.split (.box (-43) (-11) 256) (.box (-43) (-9) 256) (.box (-41) (-11) 256) (.box (-41) (-9) 256))) (.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)) (.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))) (.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128))),by decide +kernel⟩

private theorem cover05d11 : Certified face05.2 face05.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover05p12 cover05p13 cover05p14 cover05p15

private theorem cover05p16 : Certified face05.2 face05.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover05p18 : Certified face05.2 face05.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover05p20 : Certified face05.2 face05.1 (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem cover05p21 : Certified face05.2 face05.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover05p22 : Certified face05.2 face05.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover05p23 : Certified face05.2 face05.1 (-5) (-1) 64 :=
  ⟨(.split (.split (.box (-23) (-7) 256) (.box (-23) (-5) 256) (.box (-21) (-7) 256) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))) (.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)) (.split (.box (-19) (-7) 256) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.split (.box (-35) (-15) 512) (.box (-35) (-13) 512) (.box (-33) (-15) 512) (.box (-33) (-13) 512)) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))) (.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256))),by decide +kernel⟩

private theorem cover05d19 : Certified face05.2 face05.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover05p20 cover05p21 cover05p22 cover05p23

private theorem cover05p24 : Certified face05.2 face05.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover05p26 : Certified face05.2 face05.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover05p28 : Certified face05.2 face05.1 (-7) (-3) 128 :=
  ⟨(.split (.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)) (.split (.box (-27) (-11) 512) (.box (-27) (-9) 512) (.box (-25) (-11) 512) (.box (-25) (-9) 512))),by decide +kernel⟩

private theorem cover05p29 : Certified face05.2 face05.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.box (-15) (-1) 256) (.split (.split (.box (-55) (-15) 1024) (.box (-55) (-13) 1024) (.box (-53) (-15) 1024) (.box (-53) (-13) 1024)) (.box (-27) (-5) 512) (.split (.box (-51) (-15) 1024) (.box (-51) (-13) 1024) (.box (-49) (-15) 1024) (.box (-49) (-13) 1024)) (.box (-25) (-5) 512)) (.split (.box (-27) (-3) 512) (.box (-27) (-1) 512) (.box (-25) (-3) 512) (.box (-25) (-1) 512))),by decide +kernel⟩

private theorem cover05p30 : Certified face05.2 face05.1 (-5) (-3) 128 :=
  ⟨(.split (.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)) (.split (.box (-23) (-11) 512) (.box (-23) (-9) 512) (.box (-21) (-11) 512) (.box (-21) (-9) 512)) (.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)) (.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512))),by decide +kernel⟩

private theorem cover05p32 : Certified face05.2 face05.1 (-11) (-3) 256 :=
  ⟨(.split (.split (.box (-47) (-15) 1024) (.box (-47) (-13) 1024) (.box (-45) (-15) 1024) (.box (-45) (-13) 1024)) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.split (.box (-43) (-15) 1024) (.box (-43) (-13) 1024) (.box (-41) (-15) 1024) (.box (-41) (-13) 1024)) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.split (.box (-83) (-23) 2048) (.box (-83) (-21) 2048) (.box (-81) (-23) 2048) (.box (-81) (-21) 2048)) (.box (-41) (-9) 1024))),by decide +kernel⟩

private theorem cover05p33 : Certified face05.2 face05.1 (-11) (-1) 256 :=
  ⟨(.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)),by decide +kernel⟩

private theorem cover05p35 : Certified face05.2 face05.1 (-19) (-7) 512 :=
  ⟨(.split (.box (-39) (-15) 1024) (.box (-39) (-13) 1024) (.box (-37) (-15) 1024) (.box (-37) (-13) 1024)),by decide +kernel⟩

private theorem cover05p36 : Certified face05.2 face05.1 (-19) (-5) 512 :=
  ⟨(.split (.split (.box (-79) (-23) 2048) (.box (-79) (-21) 2048) (.box (-77) (-23) 2048) (.box (-77) (-21) 2048)) (.split (.box (-79) (-19) 2048) (.box (-79) (-17) 2048) (.box (-77) (-19) 2048) (.box (-77) (-17) 2048)) (.split (.box (-75) (-23) 2048) (.box (-75) (-21) 2048) (.box (-73) (-23) 2048) (.box (-73) (-21) 2048)) (.split (.box (-75) (-19) 2048) (.box (-75) (-17) 2048) (.box (-73) (-19) 2048) (.box (-73) (-17) 2048))),by decide +kernel⟩

private theorem cover05p37 : Certified face05.2 face05.1 (-17) (-7) 512 :=
  ⟨(.split (.box (-35) (-15) 1024) (.box (-35) (-13) 1024) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)),by decide +kernel⟩

private theorem cover05p38 : Certified face05.2 face05.1 (-17) (-5) 512 :=
  ⟨(.split (.split (.box (-71) (-23) 2048) (.box (-71) (-21) 2048) (.box (-69) (-23) 2048) (.box (-69) (-21) 2048)) (.split (.box (-71) (-19) 2048) (.box (-71) (-17) 2048) (.box (-69) (-19) 2048) (.box (-69) (-17) 2048)) (.split (.box (-67) (-23) 2048) (.box (-67) (-21) 2048) (.box (-65) (-23) 2048) (.box (-65) (-21) 2048)) (.split (.split (.box (-135) (-39) 4096) (.box (-135) (-37) 4096) (.box (-133) (-39) 4096) (.box (-133) (-37) 4096)) (.split (.box (-135) (-35) 4096) (.box (-135) (-33) 4096) (.box (-133) (-35) 4096) (.box (-133) (-33) 4096)) (.split (.box (-131) (-39) 4096) (.box (-131) (-37) 4096) (.box (-129) (-39) 4096) (.box (-129) (-37) 4096)) (.split (.box (-131) (-35) 4096) (.box (-131) (-33) 4096) (.box (-129) (-35) 4096) (.box (-129) (-33) 4096)))),by decide +kernel⟩

private theorem cover05d34 : Certified face05.2 face05.1 (-9) (-3) 256 :=
  merge (-9) (-3) 256 cover05p35 cover05p36 cover05p37 cover05p38

private theorem cover05p39 : Certified face05.2 face05.1 (-9) (-1) 256 :=
  ⟨(.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.split (.box (-35) (-7) 1024) (.box (-35) (-5) 1024) (.box (-33) (-7) 1024) (.box (-33) (-5) 1024)) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover05d31 : Certified face05.2 face05.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover05p32 cover05p33 cover05d34 cover05p39

private theorem cover05d27 : Certified face05.2 face05.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover05p28 cover05p29 cover05p30 cover05d31

private theorem cover05p40 : Certified face05.2 face05.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover05p42 : Certified face05.2 face05.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover05p45 : Certified face05.2 face05.1 (-15) (-7) 512 :=
  ⟨(.split (.box (-31) (-15) 1024) (.box (-31) (-13) 1024) (.box (-29) (-15) 1024) (.box (-29) (-13) 1024)),by decide +kernel⟩

private theorem cover05p47 : Certified face05.2 face05.1 (-31) (-11) 1024 :=
  ⟨(.split (.box (-63) (-23) 2048) (.box (-63) (-21) 2048) (.box (-61) (-23) 2048) (.box (-61) (-21) 2048)),by decide +kernel⟩

private theorem cover05p49 : Certified face05.2 face05.1 (-63) (-19) 2048 :=
  ⟨(.split (.box (-127) (-39) 4096) (.split (.box (-255) (-75) 8192) (.box (-255) (-73) 8192) (.box (-253) (-75) 8192) (.box (-253) (-73) 8192)) (.box (-125) (-39) 4096) (.split (.box (-251) (-75) 8192) (.box (-251) (-73) 8192) (.box (-249) (-75) 8192) (.box (-249) (-73) 8192))),by decide +kernel⟩

private theorem cover05p50 : Certified face05.2 face05.1 (-63) (-17) 2048 :=
  ⟨(.split (.split (.box (-255) (-71) 8192) (.box (-255) (-69) 8192) (.box (-253) (-71) 8192) (.box (-253) (-69) 8192)) (.box (-127) (-33) 4096) (.split (.box (-251) (-71) 8192) (.box (-251) (-69) 8192) (.box (-249) (-71) 8192) (.box (-249) (-69) 8192)) (.box (-125) (-33) 4096)),by decide +kernel⟩

private theorem cover05p52 : Certified face05.2 face05.1 (-123) (-39) 4096 :=
  ⟨(.box (-123) (-39) 4096),by decide +kernel⟩

private theorem cover05p53 : Certified face05.2 face05.1 (-123) (-37) 4096 :=
  ⟨(.split (.box (-247) (-75) 8192) (.split (.box (-495) (-147) 16384) (.box (-495) (-145) 16384) (.box (-493) (-147) 16384) (.box (-493) (-145) 16384)) (.box (-245) (-75) 8192) (.split (.box (-491) (-147) 16384) (.box (-491) (-145) 16384) (.box (-489) (-147) 16384) (.split (.box (-979) (-291) 32768) (.box (-979) (-289) 32768) (.box (-977) (-291) 32768) (.box (-977) (-289) 32768)))),by decide +kernel⟩

private theorem cover05p54 : Certified face05.2 face05.1 (-121) (-39) 4096 :=
  ⟨(.box (-121) (-39) 4096),by decide +kernel⟩

private theorem cover05p56 : Certified face05.2 face05.1 (-243) (-75) 8192 :=
  ⟨(.box (-243) (-75) 8192),by decide +kernel⟩

private theorem cover05p57 : Certified face05.2 face05.1 (-243) (-73) 8192 :=
  ⟨(.split (.box (-487) (-147) 16384) (.split (.box (-975) (-291) 32768) (.box (-975) (-289) 32768) (.box (-973) (-291) 32768) (.box (-973) (-289) 32768)) (.box (-485) (-147) 16384) (.split (.box (-971) (-291) 32768) (.box (-971) (-289) 32768) (.box (-969) (-291) 32768) (.split (.box (-1939) (-579) 65536) (.box (-1939) (-577) 65536) (.box (-1937) (-579) 65536) (.box (-1937) (-577) 65536)))),by decide +kernel⟩

private theorem cover05p58 : Certified face05.2 face05.1 (-241) (-75) 8192 :=
  ⟨(.box (-241) (-75) 8192),by decide +kernel⟩

private theorem cover05p59 : Certified face05.2 face05.1 (-241) (-73) 8192 :=
  ⟨(.split (.box (-483) (-147) 16384) (.split (.box (-967) (-291) 32768) (.split (.box (-1935) (-579) 65536) (.box (-1935) (-577) 65536) (.box (-1933) (-579) 65536) (.box (-1933) (-577) 65536)) (.box (-965) (-291) 32768) (.split (.box (-1931) (-579) 65536) (.box (-1931) (-577) 65536) (.box (-1929) (-579) 65536) (.box (-1929) (-577) 65536))) (.box (-481) (-147) 16384) (.split (.box (-963) (-291) 32768) (.split (.box (-1927) (-579) 65536) (.box (-1927) (-577) 65536) (.box (-1925) (-579) 65536) (.box (-1925) (-577) 65536)) (.box (-961) (-291) 32768) (.split (.box (-1923) (-579) 65536) (.box (-1923) (-577) 65536) (.box (-1921) (-579) 65536) (.box (-1921) (-577) 65536)))),by decide +kernel⟩

private theorem cover05d55 : Certified face05.2 face05.1 (-121) (-37) 4096 :=
  merge (-121) (-37) 4096 cover05p56 cover05p57 cover05p58 cover05p59

private theorem cover05d51 : Certified face05.2 face05.1 (-61) (-19) 2048 :=
  merge (-61) (-19) 2048 cover05p52 cover05p53 cover05p54 cover05d55

private theorem cover05p61 : Certified face05.2 face05.1 (-123) (-35) 4096 :=
  ⟨(.split (.split (.box (-495) (-143) 16384) (.box (-495) (-141) 16384) (.box (-493) (-143) 16384) (.box (-493) (-141) 16384)) (.box (-247) (-69) 8192) (.split (.box (-491) (-143) 16384) (.box (-491) (-141) 16384) (.split (.box (-979) (-287) 32768) (.box (-979) (-285) 32768) (.box (-977) (-287) 32768) (.box (-977) (-285) 32768)) (.box (-489) (-141) 16384)) (.box (-245) (-69) 8192)),by decide +kernel⟩

private theorem cover05p62 : Certified face05.2 face05.1 (-123) (-33) 4096 :=
  ⟨(.box (-123) (-33) 4096),by decide +kernel⟩

private theorem cover05p64 : Certified face05.2 face05.1 (-243) (-71) 8192 :=
  ⟨(.split (.split (.box (-975) (-287) 32768) (.box (-975) (-285) 32768) (.box (-973) (-287) 32768) (.box (-973) (-285) 32768)) (.box (-487) (-141) 16384) (.split (.box (-971) (-287) 32768) (.box (-971) (-285) 32768) (.split (.box (-1939) (-575) 65536) (.box (-1939) (-573) 65536) (.box (-1937) (-575) 65536) (.box (-1937) (-573) 65536)) (.box (-969) (-285) 32768)) (.box (-485) (-141) 16384)),by decide +kernel⟩

private theorem cover05p65 : Certified face05.2 face05.1 (-243) (-69) 8192 :=
  ⟨(.box (-243) (-69) 8192),by decide +kernel⟩

private theorem cover05p66 : Certified face05.2 face05.1 (-241) (-71) 8192 :=
  ⟨(.split (.split (.split (.box (-1935) (-575) 65536) (.box (-1935) (-573) 65536) (.box (-1933) (-575) 65536) (.box (-1933) (-573) 65536)) (.box (-967) (-285) 32768) (.split (.box (-1931) (-575) 65536) (.box (-1931) (-573) 65536) (.box (-1929) (-575) 65536) (.box (-1929) (-573) 65536)) (.box (-965) (-285) 32768)) (.box (-483) (-141) 16384) (.split (.split (.box (-1927) (-575) 65536) (.box (-1927) (-573) 65536) (.box (-1925) (-575) 65536) (.box (-1925) (-573) 65536)) (.box (-963) (-285) 32768) (.split (.box (-1923) (-575) 65536) (.box (-1923) (-573) 65536) (.split (.box (-3843) (-1151) 131072) (.box (-3843) (-1149) 131072) (.box (-3841) (-1151) 131072) (.box (-3841) (-1149) 131072)) (.split (.box (-3843) (-1147) 131072) (.box (-3843) (-1145) 131072) (.box (-3841) (-1147) 131072) (.box (-3841) (-1145) 131072))) (.box (-961) (-285) 32768)) (.box (-481) (-141) 16384)),by decide +kernel⟩

private theorem cover05p67 : Certified face05.2 face05.1 (-241) (-69) 8192 :=
  ⟨(.box (-241) (-69) 8192),by decide +kernel⟩

private theorem cover05d63 : Certified face05.2 face05.1 (-121) (-35) 4096 :=
  merge (-121) (-35) 4096 cover05p64 cover05p65 cover05p66 cover05p67

private theorem cover05p68 : Certified face05.2 face05.1 (-121) (-33) 4096 :=
  ⟨(.box (-121) (-33) 4096),by decide +kernel⟩

private theorem cover05d60 : Certified face05.2 face05.1 (-61) (-17) 2048 :=
  merge (-61) (-17) 2048 cover05p61 cover05p62 cover05d63 cover05p68

private theorem cover05d48 : Certified face05.2 face05.1 (-31) (-9) 1024 :=
  merge (-31) (-9) 1024 cover05p49 cover05p50 cover05d51 cover05d60

private theorem cover05p69 : Certified face05.2 face05.1 (-29) (-11) 1024 :=
  ⟨(.split (.box (-59) (-23) 2048) (.box (-59) (-21) 2048) (.box (-57) (-23) 2048) (.box (-57) (-21) 2048)),by decide +kernel⟩

private theorem cover05p72 : Certified face05.2 face05.1 (-119) (-39) 4096 :=
  ⟨(.box (-119) (-39) 4096),by decide +kernel⟩

private theorem cover05p73 : Certified face05.2 face05.1 (-119) (-37) 4096 :=
  ⟨(.split (.box (-239) (-75) 8192) (.split (.box (-479) (-147) 16384) (.split (.box (-959) (-291) 32768) (.split (.box (-1919) (-579) 65536) (.box (-1919) (-577) 65536) (.box (-1917) (-579) 65536) (.box (-1917) (-577) 65536)) (.box (-957) (-291) 32768) (.split (.box (-1915) (-579) 65536) (.box (-1915) (-577) 65536) (.box (-1913) (-579) 65536) (.box (-1913) (-577) 65536))) (.box (-477) (-147) 16384) (.split (.box (-955) (-291) 32768) (.box (-955) (-289) 32768) (.box (-953) (-291) 32768) (.box (-953) (-289) 32768))) (.box (-237) (-75) 8192) (.split (.box (-475) (-147) 16384) (.split (.box (-951) (-291) 32768) (.box (-951) (-289) 32768) (.box (-949) (-291) 32768) (.box (-949) (-289) 32768)) (.box (-473) (-147) 16384) (.box (-473) (-145) 16384))),by decide +kernel⟩

private theorem cover05p74 : Certified face05.2 face05.1 (-117) (-39) 4096 :=
  ⟨(.box (-117) (-39) 4096),by decide +kernel⟩

private theorem cover05p75 : Certified face05.2 face05.1 (-117) (-37) 4096 :=
  ⟨(.split (.box (-235) (-75) 8192) (.split (.box (-471) (-147) 16384) (.box (-471) (-145) 16384) (.box (-469) (-147) 16384) (.box (-469) (-145) 16384)) (.box (-233) (-75) 8192) (.split (.box (-467) (-147) 16384) (.box (-467) (-145) 16384) (.box (-465) (-147) 16384) (.box (-465) (-145) 16384))),by decide +kernel⟩

private theorem cover05d71 : Certified face05.2 face05.1 (-59) (-19) 2048 :=
  merge (-59) (-19) 2048 cover05p72 cover05p73 cover05p74 cover05p75

private theorem cover05p80 : Certified face05.2 face05.1 (-959) (-287) 32768 :=
  ⟨(.split (.split (.box (-3839) (-1151) 131072) (.box (-3839) (-1149) 131072) (.box (-3837) (-1151) 131072) (.box (-3837) (-1149) 131072)) (.split (.box (-3839) (-1147) 131072) (.box (-3839) (-1145) 131072) (.box (-3837) (-1147) 131072) (.box (-3837) (-1145) 131072)) (.split (.box (-3835) (-1151) 131072) (.box (-3835) (-1149) 131072) (.box (-3833) (-1151) 131072) (.box (-3833) (-1149) 131072)) (.split (.box (-3835) (-1147) 131072) (.box (-3835) (-1145) 131072) (.box (-3833) (-1147) 131072) (.box (-3833) (-1145) 131072))),by decide +kernel⟩

private theorem cover05p81 : Certified face05.2 face05.1 (-959) (-285) 32768 :=
  ⟨(.box (-959) (-285) 32768),by decide +kernel⟩

private theorem cover05p82 : Certified face05.2 face05.1 (-957) (-287) 32768 :=
  ⟨(.split (.split (.box (-3831) (-1151) 131072) (.box (-3831) (-1149) 131072) (.box (-3829) (-1151) 131072) (.box (-3829) (-1149) 131072)) (.split (.box (-3831) (-1147) 131072) (.box (-3831) (-1145) 131072) (.box (-3829) (-1147) 131072) (.box (-3829) (-1145) 131072)) (.split (.box (-3827) (-1151) 131072) (.box (-3827) (-1149) 131072) (.box (-3825) (-1151) 131072) (.box (-3825) (-1149) 131072)) (.split (.box (-3827) (-1147) 131072) (.box (-3827) (-1145) 131072) (.box (-3825) (-1147) 131072) (.box (-3825) (-1145) 131072))),by decide +kernel⟩

private theorem cover05p83 : Certified face05.2 face05.1 (-957) (-285) 32768 :=
  ⟨(.box (-957) (-285) 32768),by decide +kernel⟩

private theorem cover05d79 : Certified face05.2 face05.1 (-479) (-143) 16384 :=
  merge (-479) (-143) 16384 cover05p80 cover05p81 cover05p82 cover05p83

private theorem cover05p84 : Certified face05.2 face05.1 (-479) (-141) 16384 :=
  ⟨(.box (-479) (-141) 16384),by decide +kernel⟩

private theorem cover05p85 : Certified face05.2 face05.1 (-477) (-143) 16384 :=
  ⟨(.split (.split (.box (-1911) (-575) 65536) (.box (-1911) (-573) 65536) (.box (-1909) (-575) 65536) (.box (-1909) (-573) 65536)) (.split (.box (-1911) (-571) 65536) (.box (-1911) (-569) 65536) (.box (-1909) (-571) 65536) (.box (-1909) (-569) 65536)) (.split (.box (-1907) (-575) 65536) (.box (-1907) (-573) 65536) (.box (-1905) (-575) 65536) (.box (-1905) (-573) 65536)) (.split (.box (-1907) (-571) 65536) (.box (-1907) (-569) 65536) (.box (-1905) (-571) 65536) (.box (-1905) (-569) 65536))),by decide +kernel⟩

private theorem cover05p86 : Certified face05.2 face05.1 (-477) (-141) 16384 :=
  ⟨(.box (-477) (-141) 16384),by decide +kernel⟩

private theorem cover05d78 : Certified face05.2 face05.1 (-239) (-71) 8192 :=
  merge (-239) (-71) 8192 cover05d79 cover05p84 cover05p85 cover05p86

private theorem cover05p87 : Certified face05.2 face05.1 (-239) (-69) 8192 :=
  ⟨(.box (-239) (-69) 8192),by decide +kernel⟩

private theorem cover05p88 : Certified face05.2 face05.1 (-237) (-71) 8192 :=
  ⟨(.split (.split (.box (-951) (-287) 32768) (.box (-951) (-285) 32768) (.box (-949) (-287) 32768) (.box (-949) (-285) 32768)) (.box (-475) (-141) 16384) (.box (-473) (-143) 16384) (.box (-473) (-141) 16384)),by decide +kernel⟩

private theorem cover05p89 : Certified face05.2 face05.1 (-237) (-69) 8192 :=
  ⟨(.box (-237) (-69) 8192),by decide +kernel⟩

private theorem cover05d77 : Certified face05.2 face05.1 (-119) (-35) 4096 :=
  merge (-119) (-35) 4096 cover05d78 cover05p87 cover05p88 cover05p89

private theorem cover05p90 : Certified face05.2 face05.1 (-119) (-33) 4096 :=
  ⟨(.box (-119) (-33) 4096),by decide +kernel⟩

private theorem cover05p91 : Certified face05.2 face05.1 (-117) (-35) 4096 :=
  ⟨(.split (.split (.box (-471) (-143) 16384) (.box (-471) (-141) 16384) (.box (-469) (-143) 16384) (.box (-469) (-141) 16384)) (.box (-235) (-69) 8192) (.split (.box (-467) (-143) 16384) (.box (-467) (-141) 16384) (.box (-465) (-143) 16384) (.box (-465) (-141) 16384)) (.box (-233) (-69) 8192)),by decide +kernel⟩

private theorem cover05p92 : Certified face05.2 face05.1 (-117) (-33) 4096 :=
  ⟨(.box (-117) (-33) 4096),by decide +kernel⟩

private theorem cover05d76 : Certified face05.2 face05.1 (-59) (-17) 2048 :=
  merge (-59) (-17) 2048 cover05d77 cover05p90 cover05p91 cover05p92

private theorem cover05p93 : Certified face05.2 face05.1 (-57) (-19) 2048 :=
  ⟨(.split (.box (-115) (-39) 4096) (.split (.box (-231) (-75) 8192) (.box (-231) (-73) 8192) (.box (-229) (-75) 8192) (.box (-229) (-73) 8192)) (.box (-113) (-39) 4096) (.split (.box (-227) (-75) 8192) (.box (-227) (-73) 8192) (.box (-225) (-75) 8192) (.box (-225) (-73) 8192))),by decide +kernel⟩

private theorem cover05p94 : Certified face05.2 face05.1 (-57) (-17) 2048 :=
  ⟨(.split (.split (.box (-231) (-71) 8192) (.box (-231) (-69) 8192) (.box (-229) (-71) 8192) (.box (-229) (-69) 8192)) (.box (-115) (-33) 4096) (.split (.box (-227) (-71) 8192) (.box (-227) (-69) 8192) (.box (-225) (-71) 8192) (.box (-225) (-69) 8192)) (.box (-113) (-33) 4096)),by decide +kernel⟩

private theorem cover05d70 : Certified face05.2 face05.1 (-29) (-9) 1024 :=
  merge (-29) (-9) 1024 cover05d71 cover05d76 cover05p93 cover05p94

private theorem cover05d46 : Certified face05.2 face05.1 (-15) (-5) 512 :=
  merge (-15) (-5) 512 cover05p47 cover05d48 cover05p69 cover05d70

private theorem cover05p95 : Certified face05.2 face05.1 (-13) (-7) 512 :=
  ⟨(.split (.box (-27) (-15) 1024) (.box (-27) (-13) 1024) (.box (-25) (-15) 1024) (.box (-25) (-13) 1024)),by decide +kernel⟩

private theorem cover05p96 : Certified face05.2 face05.1 (-13) (-5) 512 :=
  ⟨(.split (.split (.box (-55) (-23) 2048) (.box (-55) (-21) 2048) (.box (-53) (-23) 2048) (.box (-53) (-21) 2048)) (.split (.split (.box (-111) (-39) 4096) (.box (-111) (-37) 4096) (.box (-109) (-39) 4096) (.box (-109) (-37) 4096)) (.split (.box (-111) (-35) 4096) (.box (-111) (-33) 4096) (.box (-109) (-35) 4096) (.box (-109) (-33) 4096)) (.split (.box (-107) (-39) 4096) (.box (-107) (-37) 4096) (.box (-105) (-39) 4096) (.box (-105) (-37) 4096)) (.split (.box (-107) (-35) 4096) (.box (-107) (-33) 4096) (.box (-105) (-35) 4096) (.box (-105) (-33) 4096))) (.split (.box (-51) (-23) 2048) (.box (-51) (-21) 2048) (.box (-49) (-23) 2048) (.box (-49) (-21) 2048)) (.split (.split (.box (-103) (-39) 4096) (.box (-103) (-37) 4096) (.box (-101) (-39) 4096) (.box (-101) (-37) 4096)) (.box (-51) (-17) 2048) (.box (-49) (-19) 2048) (.box (-49) (-17) 2048))),by decide +kernel⟩

private theorem cover05d44 : Certified face05.2 face05.1 (-7) (-3) 256 :=
  merge (-7) (-3) 256 cover05p45 cover05d46 cover05p95 cover05p96

private theorem cover05p97 : Certified face05.2 face05.1 (-7) (-1) 256 :=
  ⟨(.split (.split (.box (-31) (-7) 1024) (.box (-31) (-5) 1024) (.split (.box (-59) (-15) 2048) (.box (-59) (-13) 2048) (.box (-57) (-15) 2048) (.box (-57) (-13) 2048)) (.box (-29) (-5) 1024)) (.box (-15) (-1) 512) (.split (.split (.box (-55) (-15) 2048) (.box (-55) (-13) 2048) (.box (-53) (-15) 2048) (.box (-53) (-13) 2048)) (.box (-27) (-5) 1024) (.split (.box (-51) (-15) 2048) (.box (-51) (-13) 2048) (.box (-49) (-15) 2048) (.box (-49) (-13) 2048)) (.box (-25) (-5) 1024)) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover05p98 : Certified face05.2 face05.1 (-5) (-3) 256 :=
  ⟨(.split (.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)) (.split (.box (-23) (-11) 1024) (.split (.box (-47) (-19) 2048) (.box (-47) (-17) 2048) (.box (-45) (-19) 2048) (.box (-45) (-17) 2048)) (.box (-21) (-11) 1024) (.split (.box (-43) (-19) 2048) (.box (-43) (-17) 2048) (.box (-41) (-19) 2048) (.box (-41) (-17) 2048))) (.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)) (.split (.box (-19) (-11) 1024) (.split (.box (-39) (-19) 2048) (.box (-39) (-17) 2048) (.box (-37) (-19) 2048) (.box (-37) (-17) 2048)) (.box (-17) (-11) 1024) (.split (.box (-35) (-19) 2048) (.box (-35) (-17) 2048) (.box (-33) (-19) 2048) (.box (-33) (-17) 2048)))),by decide +kernel⟩

private theorem cover05p99 : Certified face05.2 face05.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.split (.box (-47) (-15) 2048) (.box (-47) (-13) 2048) (.box (-45) (-15) 2048) (.box (-45) (-13) 2048)) (.box (-23) (-5) 1024) (.split (.box (-43) (-15) 2048) (.box (-43) (-13) 2048) (.box (-41) (-15) 2048) (.box (-41) (-13) 2048)) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.box (-17) (-7) 1024) (.box (-17) (-5) 1024)) (.box (-9) (-1) 512)),by decide +kernel⟩

private theorem cover05d43 : Certified face05.2 face05.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover05d44 cover05p97 cover05p98 cover05p99

private theorem cover05p100 : Certified face05.2 face05.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover05p102 : Certified face05.2 face05.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.box (-15) (-9) 1024) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover05p103 : Certified face05.2 face05.1 (-3) (-1) 256 :=
  ⟨(.split (.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)) (.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem cover05p104 : Certified face05.2 face05.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover05p106 : Certified face05.2 face05.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover05p107 : Certified face05.2 face05.1 (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.box (-9) (-5) 2048)) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.box (-9) (-3) 2048) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem cover05p108 : Certified face05.2 face05.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover05p110 : Certified face05.2 face05.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.box (-5) (-5) 2048)),by decide +kernel⟩

private theorem cover05p111 : Certified face05.2 face05.1 (-3) (-1) 1024 :=
  ⟨(.split (.split (.box (-15) (-7) 4096) (.box (-15) (-5) 4096) (.box (-13) (-7) 4096) (.box (-13) (-5) 4096)) (.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)) (.split (.box (-11) (-7) 4096) (.split (.box (-23) (-11) 8192) (.box (-23) (-9) 8192) (.box (-21) (-11) 8192) (.box (-21) (-9) 8192)) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)) (.split (.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.box (-21) (-7) 8192) (.box (-21) (-5) 8192)) (.box (-11) (-1) 4096) (.split (.box (-19) (-7) 8192) (.box (-19) (-5) 8192) (.box (-17) (-7) 8192) (.box (-17) (-5) 8192)) (.split (.box (-19) (-3) 8192) (.box (-19) (-1) 8192) (.box (-17) (-3) 8192) (.box (-17) (-1) 8192)))),by decide +kernel⟩

private theorem cover05p112 : Certified face05.2 face05.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover05p113 : Certified face05.2 face05.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover05d109 : Certified face05.2 face05.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover05p110 cover05p111 cover05p112 cover05p113

private theorem cover05d105 : Certified face05.2 face05.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover05p106 cover05p107 cover05p108 cover05d109

private theorem cover05d101 : Certified face05.2 face05.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover05p102 cover05p103 cover05p104 cover05d105

private theorem cover05d41 : Certified face05.2 face05.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover05p42 cover05d43 cover05p100 cover05d101

private theorem cover05d25 : Certified face05.2 face05.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover05p26 cover05d27 cover05p40 cover05d41

private theorem cover05d17 : Certified face05.2 face05.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover05p18 cover05d19 cover05p24 cover05d25

private theorem cover05d9 : Certified face05.2 face05.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover05p10 cover05d11 cover05p16 cover05d17

private theorem cover05d5 : Certified face05.2 face05.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover05p6 cover05p7 cover05p8 cover05d9

private theorem cover05d1 : Certified face05.2 face05.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover05p2 cover05p3 cover05p4 cover05d5

private theorem cover05p115 : Certified face05.2 face05.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover05p116 : Certified face05.2 face05.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover05p118 : Certified face05.2 face05.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.box (-5) 1 16) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover05p119 : Certified face05.2 face05.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover05p121 : Certified face05.2 face05.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover05p122 : Certified face05.2 face05.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover05p124 : Certified face05.2 face05.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover05p125 : Certified face05.2 face05.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover05p128 : Certified face05.2 face05.1 (-7) 1 128 :=
  ⟨(.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)),by decide +kernel⟩

private theorem cover05p129 : Certified face05.2 face05.1 (-7) 3 128 :=
  ⟨(.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)),by decide +kernel⟩

private theorem cover05p130 : Certified face05.2 face05.1 (-5) 1 128 :=
  ⟨(.split (.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)) (.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)) (.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.box (-17) 3 512)) (.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512))),by decide +kernel⟩

private theorem cover05p131 : Certified face05.2 face05.1 (-5) 3 128 :=
  ⟨(.split (.split (.box (-23) 9 512) (.box (-23) 11 512) (.box (-21) 9 512) (.box (-21) 11 512)) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.box (-9) 7 256)),by decide +kernel⟩

private theorem cover05d127 : Certified face05.2 face05.1 (-3) 1 64 :=
  merge (-3) 1 64 cover05p128 cover05p129 cover05p130 cover05p131

private theorem cover05p132 : Certified face05.2 face05.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover05p134 : Certified face05.2 face05.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.split (.box (-15) 5 512) (.box (-15) 7 512) (.box (-13) 5 512) (.box (-13) 7 512)) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.split (.box (-19) 5 1024) (.box (-19) 7 1024) (.box (-17) 5 1024) (.box (-17) 7 1024))) (.split (.split (.box (-23) 9 1024) (.box (-23) 11 1024) (.box (-21) 9 1024) (.box (-21) 11 1024)) (.split (.box (-23) 13 1024) (.box (-23) 15 1024) (.box (-21) 13 1024) (.box (-21) 15 1024)) (.split (.box (-19) 9 1024) (.box (-19) 11 1024) (.box (-17) 9 1024) (.box (-17) 11 1024)) (.split (.box (-19) 13 1024) (.box (-19) 15 1024) (.box (-17) 13 1024) (.box (-17) 15 1024)))),by decide +kernel⟩

private theorem cover05p135 : Certified face05.2 face05.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover05p138 : Certified face05.2 face05.1 (-7) 1 512 :=
  ⟨(.box (-7) 1 512),by decide +kernel⟩

private theorem cover05p139 : Certified face05.2 face05.1 (-7) 3 512 :=
  ⟨(.split (.box (-15) 5 1024) (.split (.box (-31) 13 2048) (.box (-31) 15 2048) (.box (-29) 13 2048) (.box (-29) 15 2048)) (.box (-13) 5 1024) (.split (.box (-27) 13 2048) (.split (.box (-55) 29 4096) (.box (-55) 31 4096) (.box (-53) 29 4096) (.box (-53) 31 4096)) (.box (-25) 13 2048) (.split (.box (-51) 29 4096) (.split (.box (-103) 61 8192) (.box (-103) 63 8192) (.box (-101) 61 8192) (.box (-101) 63 8192)) (.box (-49) 29 4096) (.split (.box (-99) 61 8192) (.box (-99) 63 8192) (.box (-97) 61 8192) (.box (-97) 63 8192))))),by decide +kernel⟩

private theorem cover05p140 : Certified face05.2 face05.1 (-5) 1 512 :=
  ⟨(.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)),by decide +kernel⟩

private theorem cover05p141 : Certified face05.2 face05.1 (-5) 3 512 :=
  ⟨(.split (.box (-11) 5 1024) (.split (.box (-23) 13 2048) (.split (.box (-47) 29 4096) (.box (-47) 31 4096) (.box (-45) 29 4096) (.box (-45) 31 4096)) (.box (-21) 13 2048) (.box (-21) 15 2048)) (.box (-9) 5 1024) (.box (-9) 7 1024)),by decide +kernel⟩

private theorem cover05d137 : Certified face05.2 face05.1 (-3) 1 256 :=
  merge (-3) 1 256 cover05p138 cover05p139 cover05p140 cover05p141

private theorem cover05p144 : Certified face05.2 face05.1 (-15) 9 1024 :=
  ⟨(.split (.box (-31) 17 2048) (.box (-31) 19 2048) (.box (-29) 17 2048) (.box (-29) 19 2048)),by decide +kernel⟩

private theorem cover05p145 : Certified face05.2 face05.1 (-15) 11 1024 :=
  ⟨(.split (.box (-31) 21 2048) (.box (-31) 23 2048) (.box (-29) 21 2048) (.box (-29) 23 2048)),by decide +kernel⟩

private theorem cover05p147 : Certified face05.2 face05.1 (-27) 17 2048 :=
  ⟨(.split (.box (-55) 33 4096) (.box (-55) 35 4096) (.box (-53) 33 4096) (.box (-53) 35 4096)),by decide +kernel⟩

private theorem cover05p148 : Certified face05.2 face05.1 (-27) 19 2048 :=
  ⟨(.split (.box (-55) 37 4096) (.box (-55) 39 4096) (.box (-53) 37 4096) (.box (-53) 39 4096)),by decide +kernel⟩

private theorem cover05p150 : Certified face05.2 face05.1 (-51) 33 4096 :=
  ⟨(.split (.split (.box (-207) 129 16384) (.box (-207) 131 16384) (.box (-205) 129 16384) (.box (-205) 131 16384)) (.split (.box (-207) 133 16384) (.box (-207) 135 16384) (.box (-205) 133 16384) (.box (-205) 135 16384)) (.split (.box (-203) 129 16384) (.split (.box (-407) 261 32768) (.box (-407) 263 32768) (.box (-405) 261 32768) (.box (-405) 263 32768)) (.box (-201) 129 16384) (.split (.box (-403) 261 32768) (.box (-403) 263 32768) (.box (-401) 261 32768) (.box (-401) 263 32768))) (.split (.split (.box (-407) 265 32768) (.box (-407) 267 32768) (.box (-405) 265 32768) (.box (-405) 267 32768)) (.box (-203) 135 16384) (.split (.box (-403) 265 32768) (.box (-403) 267 32768) (.box (-401) 265 32768) (.box (-401) 267 32768)) (.box (-201) 135 16384))),by decide +kernel⟩

private theorem cover05p151 : Certified face05.2 face05.1 (-51) 35 4096 :=
  ⟨(.split (.box (-103) 69 8192) (.box (-103) 71 8192) (.box (-101) 69 8192) (.box (-101) 71 8192)),by decide +kernel⟩

private theorem cover05p152 : Certified face05.2 face05.1 (-49) 33 4096 :=
  ⟨(.split (.split (.box (-199) 129 16384) (.box (-199) 131 16384) (.box (-197) 129 16384) (.box (-197) 131 16384)) (.split (.box (-199) 133 16384) (.box (-199) 135 16384) (.box (-197) 133 16384) (.box (-197) 135 16384)) (.box (-97) 65 8192) (.box (-97) 67 8192)),by decide +kernel⟩

private theorem cover05p153 : Certified face05.2 face05.1 (-49) 35 4096 :=
  ⟨(.split (.box (-99) 69 8192) (.box (-99) 71 8192) (.box (-97) 69 8192) (.box (-97) 71 8192)),by decide +kernel⟩

private theorem cover05d149 : Certified face05.2 face05.1 (-25) 17 2048 :=
  merge (-25) 17 2048 cover05p150 cover05p151 cover05p152 cover05p153

private theorem cover05p154 : Certified face05.2 face05.1 (-25) 19 2048 :=
  ⟨(.split (.box (-51) 37 4096) (.box (-51) 39 4096) (.box (-49) 37 4096) (.box (-49) 39 4096)),by decide +kernel⟩

private theorem cover05d146 : Certified face05.2 face05.1 (-13) 9 1024 :=
  merge (-13) 9 1024 cover05p147 cover05p148 cover05d149 cover05p154

private theorem cover05p155 : Certified face05.2 face05.1 (-13) 11 1024 :=
  ⟨(.split (.box (-27) 21 2048) (.box (-27) 23 2048) (.box (-25) 21 2048) (.box (-25) 23 2048)),by decide +kernel⟩

private theorem cover05d143 : Certified face05.2 face05.1 (-7) 5 512 :=
  merge (-7) 5 512 cover05p144 cover05p145 cover05d146 cover05p155

private theorem cover05p156 : Certified face05.2 face05.1 (-7) 7 512 :=
  ⟨(.split (.box (-15) 13 1024) (.box (-15) 15 1024) (.box (-13) 13 1024) (.box (-13) 15 1024)),by decide +kernel⟩

private theorem cover05p157 : Certified face05.2 face05.1 (-5) 5 512 :=
  ⟨(.split (.split (.split (.box (-47) 33 4096) (.box (-47) 35 4096) (.box (-45) 33 4096) (.box (-45) 35 4096)) (.box (-23) 19 2048) (.box (-21) 17 2048) (.box (-21) 19 2048)) (.box (-11) 11 1024) (.box (-9) 9 1024) (.box (-9) 11 1024)),by decide +kernel⟩

private theorem cover05p158 : Certified face05.2 face05.1 (-5) 7 512 :=
  ⟨(.split (.box (-11) 13 1024) (.box (-11) 15 1024) (.box (-9) 13 1024) (.box (-9) 15 1024)),by decide +kernel⟩

private theorem cover05d142 : Certified face05.2 face05.1 (-3) 3 256 :=
  merge (-3) 3 256 cover05d143 cover05p156 cover05p157 cover05p158

private theorem cover05p160 : Certified face05.2 face05.1 (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem cover05p161 : Certified face05.2 face05.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem cover05p163 : Certified face05.2 face05.1 (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem cover05p164 : Certified face05.2 face05.1 (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem cover05p165 : Certified face05.2 face05.1 (-1) 1 1024 :=
  ⟨(.split (.split (.split (.box (-15) 1 8192) (.box (-15) 3 8192) (.box (-13) 1 8192) (.box (-13) 3 8192)) (.split (.box (-15) 5 8192) (.box (-15) 7 8192) (.box (-13) 5 8192) (.box (-13) 7 8192)) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.split (.box (-11) 9 8192) (.box (-11) 11 8192) (.box (-9) 9 8192) (.box (-9) 11 8192)) (.split (.box (-11) 13 8192) (.box (-11) 15 8192) (.box (-9) 13 8192) (.box (-9) 15 8192))) (.split (.box (-3) 1 4096) (.box (-3) 3 4096) (.box (-1) 1 4096) (.box (-1) 3 4096)) (.split (.box (-3) 5 4096) (.box (-3) 7 4096) (.box (-1) 5 4096) (.box (-1) 7 4096))),by decide +kernel⟩

private theorem cover05p166 : Certified face05.2 face05.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.box (-3) 7 2048) (.split (.box (-3) 9 4096) (.box (-3) 11 4096) (.box (-1) 9 4096) (.box (-1) 11 4096)) (.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.box (-1) 13 4096) (.box (-1) 15 4096))),by decide +kernel⟩

private theorem cover05d162 : Certified face05.2 face05.1 (-1) 1 512 :=
  merge (-1) 1 512 cover05p163 cover05p164 cover05p165 cover05p166

private theorem cover05p167 : Certified face05.2 face05.1 (-1) 3 512 :=
  ⟨(.split (.box (-3) 5 1024) (.box (-3) 7 1024) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem cover05d159 : Certified face05.2 face05.1 (-1) 1 256 :=
  merge (-1) 1 256 cover05p160 cover05p161 cover05d162 cover05p167

private theorem cover05p168 : Certified face05.2 face05.1 (-1) 3 256 :=
  ⟨(.split (.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)) (.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.box (-1) 9 1024) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem cover05d136 : Certified face05.2 face05.1 (-1) 1 128 :=
  merge (-1) 1 128 cover05d137 cover05d142 cover05d159 cover05p168

private theorem cover05p170 : Certified face05.2 face05.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover05p171 : Certified face05.2 face05.1 (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem cover05p172 : Certified face05.2 face05.1 (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.split (.box (-3) 37 2048) (.box (-3) 39 2048) (.box (-1) 37 2048) (.box (-1) 39 2048))) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover05p173 : Certified face05.2 face05.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.split (.box (-3) 49 2048) (.box (-3) 51 2048) (.box (-1) 49 2048) (.box (-1) 51 2048)) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover05d169 : Certified face05.2 face05.1 (-1) 3 128 :=
  merge (-1) 3 128 cover05p170 cover05p171 cover05p172 cover05p173

private theorem cover05d133 : Certified face05.2 face05.1 (-1) 1 64 :=
  merge (-1) 1 64 cover05p134 cover05p135 cover05d136 cover05d169

private theorem cover05p174 : Certified face05.2 face05.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover05d126 : Certified face05.2 face05.1 (-1) 1 32 :=
  merge (-1) 1 32 cover05d127 cover05p132 cover05d133 cover05p174

private theorem cover05p175 : Certified face05.2 face05.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover05d123 : Certified face05.2 face05.1 (-1) 1 16 :=
  merge (-1) 1 16 cover05p124 cover05p125 cover05d126 cover05p175

private theorem cover05p176 : Certified face05.2 face05.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover05d120 : Certified face05.2 face05.1 (-1) 1 8 :=
  merge (-1) 1 8 cover05p121 cover05p122 cover05d123 cover05p176

private theorem cover05p177 : Certified face05.2 face05.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover05d117 : Certified face05.2 face05.1 (-1) 1 4 :=
  merge (-1) 1 4 cover05p118 cover05p119 cover05d120 cover05p177

private theorem cover05p178 : Certified face05.2 face05.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover05d114 : Certified face05.2 face05.1 (-1) 1 2 :=
  merge (-1) 1 2 cover05p115 cover05p116 cover05d117 cover05p178

private theorem cover05p180 : Certified face05.2 face05.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover05p182 : Certified face05.2 face05.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover05p184 : Certified face05.2 face05.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover05p186 : Certified face05.2 face05.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover05p187 : Certified face05.2 face05.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover05p188 : Certified face05.2 face05.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover05p189 : Certified face05.2 face05.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover05d185 : Certified face05.2 face05.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover05p186 cover05p187 cover05p188 cover05p189

private theorem cover05p190 : Certified face05.2 face05.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover05p191 : Certified face05.2 face05.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover05d183 : Certified face05.2 face05.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover05p184 cover05d185 cover05p190 cover05p191

private theorem cover05p192 : Certified face05.2 face05.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover05p193 : Certified face05.2 face05.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover05d181 : Certified face05.2 face05.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover05p182 cover05d183 cover05p192 cover05p193

private theorem cover05p194 : Certified face05.2 face05.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover05p195 : Certified face05.2 face05.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover05d179 : Certified face05.2 face05.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover05p180 cover05d181 cover05p194 cover05p195

private theorem cover05p204 : Certified face05.2 face05.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)) (.split (.box 1 13 4096) (.box 1 15 4096) (.box 3 13 4096) (.box 3 15 4096)) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover05p206 : Certified face05.2 face05.1 1 5 1024 :=
  ⟨(.split (.split (.box 1 17 4096) (.box 1 19 4096) (.box 3 17 4096) (.box 3 19 4096)) (.split (.box 1 21 4096) (.box 1 23 4096) (.box 3 21 4096) (.box 3 23 4096)) (.box 3 9 2048) (.split (.box 5 21 4096) (.box 5 23 4096) (.box 7 21 4096) (.box 7 23 4096))),by decide +kernel⟩

private theorem cover05p207 : Certified face05.2 face05.1 1 7 1024 :=
  ⟨(.split (.split (.box 1 25 4096) (.box 1 27 4096) (.box 3 25 4096) (.box 3 27 4096)) (.split (.box 1 29 4096) (.box 1 31 4096) (.box 3 29 4096) (.box 3 31 4096)) (.split (.box 5 25 4096) (.box 5 27 4096) (.box 7 25 4096) (.box 7 27 4096)) (.split (.box 5 29 4096) (.box 5 31 4096) (.box 7 29 4096) (.box 7 31 4096))),by decide +kernel⟩

private theorem cover05p208 : Certified face05.2 face05.1 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem cover05p209 : Certified face05.2 face05.1 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem cover05d205 : Certified face05.2 face05.1 1 3 512 :=
  merge 1 3 512 cover05p206 cover05p207 cover05p208 cover05p209

private theorem cover05p210 : Certified face05.2 face05.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover05p211 : Certified face05.2 face05.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover05d203 : Certified face05.2 face05.1 1 1 256 :=
  merge 1 1 256 cover05p204 cover05d205 cover05p210 cover05p211

private theorem cover05p213 : Certified face05.2 face05.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.split (.box 5 33 4096) (.box 5 35 4096) (.box 7 33 4096) (.box 7 35 4096)) (.split (.box 5 37 4096) (.box 5 39 4096) (.box 7 37 4096) (.box 7 39 4096))) (.split (.box 1 21 2048) (.box 1 23 2048) (.split (.box 5 41 4096) (.box 5 43 4096) (.box 7 41 4096) (.box 7 43 4096)) (.split (.box 5 45 4096) (.box 5 47 4096) (.box 7 45 4096) (.box 7 47 4096))) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover05p214 : Certified face05.2 face05.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover05p215 : Certified face05.2 face05.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover05p216 : Certified face05.2 face05.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover05d212 : Certified face05.2 face05.1 1 3 256 :=
  merge 1 3 256 cover05p213 cover05p214 cover05p215 cover05p216

private theorem cover05p217 : Certified face05.2 face05.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover05p218 : Certified face05.2 face05.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover05d202 : Certified face05.2 face05.1 1 1 128 :=
  merge 1 1 128 cover05d203 cover05d212 cover05p217 cover05p218

private theorem cover05p221 : Certified face05.2 face05.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover05p222 : Certified face05.2 face05.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.split (.box 1 93 4096) (.box 1 95 4096) (.box 3 93 4096) (.box 3 95 4096)) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover05p223 : Certified face05.2 face05.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover05p224 : Certified face05.2 face05.1 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.split (.box 9 45 2048) (.box 9 47 2048) (.box 11 45 2048) (.box 11 47 2048)) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover05d220 : Certified face05.2 face05.1 1 5 256 :=
  merge 1 5 256 cover05p221 cover05p222 cover05p223 cover05p224

private theorem cover05p226 : Certified face05.2 face05.1 1 13 512 :=
  ⟨(.split (.split (.split (.box 1 97 4096) (.box 1 99 4096) (.box 3 97 4096) (.box 3 99 4096)) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover05p227 : Certified face05.2 face05.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover05p228 : Certified face05.2 face05.1 3 13 512 :=
  ⟨(.split (.split (.box 9 49 2048) (.box 9 51 2048) (.box 11 49 2048) (.box 11 51 2048)) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover05p229 : Certified face05.2 face05.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover05d225 : Certified face05.2 face05.1 1 7 256 :=
  merge 1 7 256 cover05p226 cover05p227 cover05p228 cover05p229

private theorem cover05p230 : Certified face05.2 face05.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover05p231 : Certified face05.2 face05.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover05d219 : Certified face05.2 face05.1 1 3 128 :=
  merge 1 3 128 cover05d220 cover05d225 cover05p230 cover05p231

private theorem cover05p232 : Certified face05.2 face05.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover05p233 : Certified face05.2 face05.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover05d201 : Certified face05.2 face05.1 1 1 64 :=
  merge 1 1 64 cover05d202 cover05d219 cover05p232 cover05p233

private theorem cover05p234 : Certified face05.2 face05.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.split (.box 5 33 1024) (.box 5 35 1024) (.box 7 33 1024) (.box 7 35 1024)) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover05p235 : Certified face05.2 face05.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover05p236 : Certified face05.2 face05.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover05d200 : Certified face05.2 face05.1 1 1 32 :=
  merge 1 1 32 cover05d201 cover05p234 cover05p235 cover05p236

private theorem cover05p237 : Certified face05.2 face05.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover05p238 : Certified face05.2 face05.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover05p239 : Certified face05.2 face05.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover05d199 : Certified face05.2 face05.1 1 1 16 :=
  merge 1 1 16 cover05d200 cover05p237 cover05p238 cover05p239

private theorem cover05p240 : Certified face05.2 face05.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover05p241 : Certified face05.2 face05.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover05p242 : Certified face05.2 face05.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover05d198 : Certified face05.2 face05.1 1 1 8 :=
  merge 1 1 8 cover05d199 cover05p240 cover05p241 cover05p242

private theorem cover05p243 : Certified face05.2 face05.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover05p244 : Certified face05.2 face05.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover05p245 : Certified face05.2 face05.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover05d197 : Certified face05.2 face05.1 1 1 4 :=
  merge 1 1 4 cover05d198 cover05p243 cover05p244 cover05p245

private theorem cover05p246 : Certified face05.2 face05.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover05p247 : Certified face05.2 face05.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover05p248 : Certified face05.2 face05.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover05d196 : Certified face05.2 face05.1 1 1 2 :=
  merge 1 1 2 cover05d197 cover05p246 cover05p247 cover05p248

private theorem cover05d0 : Certified face05.2 face05.1 0 0 1 :=
  merge 0 0 1 cover05d1 cover05d114 cover05d179 cover05d196

theorem cover05 : Certified face05.2 face05.1 0 0 1 := cover05d0

end Page.Affine.Box
