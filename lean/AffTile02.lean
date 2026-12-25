module

public import AffVerify

@[expose] public section

namespace Page.Affine.Box

private theorem cover02p2 : Certified face02.2 face02.1 (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem cover02p3 : Certified face02.2 face02.1 (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem cover02p4 : Certified face02.2 face02.1 (-1) (-3) 4 :=
  ⟨(.split (.box (-3) (-7) 8) (.split (.box (-7) (-11) 16) (.box (-7) (-9) 16) (.box (-5) (-11) 16) (.box (-5) (-9) 16)) (.box (-1) (-7) 8) (.box (-1) (-5) 8)),by decide +kernel⟩

private theorem cover02p6 : Certified face02.2 face02.1 (-3) (-3) 8 :=
  ⟨(.split (.box (-7) (-7) 16) (.box (-7) (-5) 16) (.split (.box (-11) (-15) 32) (.box (-11) (-13) 32) (.box (-9) (-15) 32) (.box (-9) (-13) 32)) (.split (.box (-11) (-11) 32) (.box (-11) (-9) 32) (.box (-9) (-11) 32) (.box (-9) (-9) 32))),by decide +kernel⟩

private theorem cover02p7 : Certified face02.2 face02.1 (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.split (.box (-11) (-7) 32) (.box (-11) (-5) 32) (.split (.box (-19) (-15) 64) (.box (-19) (-13) 64) (.box (-17) (-15) 64) (.box (-17) (-13) 64)) (.split (.box (-19) (-11) 64) (.box (-19) (-9) 64) (.box (-17) (-11) 64) (.box (-17) (-9) 64))) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.box (-9) (-1) 32))),by decide +kernel⟩

private theorem cover02p8 : Certified face02.2 face02.1 (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.split (.box (-7) (-11) 32) (.box (-7) (-9) 32) (.box (-5) (-11) 32) (.box (-5) (-9) 32)) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem cover02p10 : Certified face02.2 face02.1 (-3) (-3) 16 :=
  ⟨(.split (.split (.box (-15) (-15) 64) (.box (-15) (-13) 64) (.box (-13) (-15) 64) (.box (-13) (-13) 64)) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.box (-9) (-9) 64))),by decide +kernel⟩

private theorem cover02p12 : Certified face02.2 face02.1 (-7) (-3) 32 :=
  ⟨(.split (.split (.box (-31) (-15) 128) (.box (-31) (-13) 128) (.box (-29) (-15) 128) (.box (-29) (-13) 128)) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.split (.box (-27) (-15) 128) (.box (-27) (-13) 128) (.box (-25) (-15) 128) (.box (-25) (-13) 128)) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem cover02p13 : Certified face02.2 face02.1 (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem cover02p14 : Certified face02.2 face02.1 (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem cover02p16 : Certified face02.2 face02.1 (-11) (-3) 64 :=
  ⟨(.split (.split (.box (-47) (-15) 256) (.box (-47) (-13) 256) (.box (-45) (-15) 256) (.box (-45) (-13) 256)) (.box (-23) (-5) 128) (.split (.box (-43) (-15) 256) (.box (-43) (-13) 256) (.box (-41) (-15) 256) (.box (-41) (-13) 256)) (.split (.box (-43) (-11) 256) (.box (-43) (-9) 256) (.box (-41) (-11) 256) (.box (-41) (-9) 256))),by decide +kernel⟩

private theorem cover02p17 : Certified face02.2 face02.1 (-11) (-1) 64 :=
  ⟨(.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem cover02p18 : Certified face02.2 face02.1 (-9) (-3) 64 :=
  ⟨(.split (.split (.box (-39) (-15) 256) (.box (-39) (-13) 256) (.box (-37) (-15) 256) (.box (-37) (-13) 256)) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.split (.box (-35) (-15) 256) (.box (-35) (-13) 256) (.box (-33) (-15) 256) (.box (-33) (-13) 256)) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))),by decide +kernel⟩

private theorem cover02p19 : Certified face02.2 face02.1 (-9) (-1) 64 :=
  ⟨(.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)) (.box (-17) (-1) 128)),by decide +kernel⟩

private theorem cover02d15 : Certified face02.2 face02.1 (-5) (-1) 32 :=
  merge (-5) (-1) 32 cover02p16 cover02p17 cover02p18 cover02p19

private theorem cover02d11 : Certified face02.2 face02.1 (-3) (-1) 16 :=
  merge (-3) (-1) 16 cover02p12 cover02p13 cover02p14 cover02d15

private theorem cover02p20 : Certified face02.2 face02.1 (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.box (-7) (-9) 64) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem cover02p22 : Certified face02.2 face02.1 (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem cover02p24 : Certified face02.2 face02.1 (-7) (-3) 64 :=
  ⟨(.split (.split (.box (-31) (-15) 256) (.box (-31) (-13) 256) (.box (-29) (-15) 256) (.box (-29) (-13) 256)) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.split (.box (-59) (-19) 512) (.box (-59) (-17) 512) (.box (-57) (-19) 512) (.box (-57) (-17) 512))) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.split (.box (-55) (-19) 512) (.box (-55) (-17) 512) (.box (-53) (-19) 512) (.box (-53) (-17) 512)) (.box (-25) (-11) 256) (.split (.box (-51) (-19) 512) (.box (-51) (-17) 512) (.box (-49) (-19) 512) (.box (-49) (-17) 512)))),by decide +kernel⟩

private theorem cover02p25 : Certified face02.2 face02.1 (-7) (-1) 64 :=
  ⟨(.split (.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.split (.box (-51) (-15) 512) (.box (-51) (-13) 512) (.box (-49) (-15) 512) (.box (-49) (-13) 512)) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem cover02p26 : Certified face02.2 face02.1 (-5) (-3) 64 :=
  ⟨(.split (.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)) (.split (.box (-23) (-11) 256) (.split (.box (-47) (-19) 512) (.box (-47) (-17) 512) (.box (-45) (-19) 512) (.box (-45) (-17) 512)) (.box (-21) (-11) 256) (.split (.box (-43) (-19) 512) (.box (-43) (-17) 512) (.box (-41) (-19) 512) (.box (-41) (-17) 512))) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem cover02p28 : Certified face02.2 face02.1 (-11) (-3) 128 :=
  ⟨(.split (.split (.box (-47) (-15) 512) (.box (-47) (-13) 512) (.box (-45) (-15) 512) (.box (-45) (-13) 512)) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.split (.box (-43) (-15) 512) (.box (-43) (-13) 512) (.box (-41) (-15) 512) (.split (.box (-83) (-27) 1024) (.box (-83) (-25) 1024) (.box (-81) (-27) 1024) (.box (-81) (-25) 1024))) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem cover02p29 : Certified face02.2 face02.1 (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem cover02p31 : Certified face02.2 face02.1 (-19) (-7) 256 :=
  ⟨(.split (.box (-39) (-15) 512) (.split (.box (-79) (-27) 1024) (.box (-79) (-25) 1024) (.box (-77) (-27) 1024) (.box (-77) (-25) 1024)) (.box (-37) (-15) 512) (.split (.box (-75) (-27) 1024) (.box (-75) (-25) 1024) (.box (-73) (-27) 1024) (.box (-73) (-25) 1024))),by decide +kernel⟩

private theorem cover02p32 : Certified face02.2 face02.1 (-19) (-5) 256 :=
  ⟨(.split (.split (.box (-79) (-23) 1024) (.box (-79) (-21) 1024) (.box (-77) (-23) 1024) (.box (-77) (-21) 1024)) (.box (-39) (-9) 512) (.split (.box (-75) (-23) 1024) (.box (-75) (-21) 1024) (.box (-73) (-23) 1024) (.box (-73) (-21) 1024)) (.box (-37) (-9) 512)),by decide +kernel⟩

private theorem cover02p33 : Certified face02.2 face02.1 (-17) (-7) 256 :=
  ⟨(.split (.box (-35) (-15) 512) (.split (.box (-71) (-27) 1024) (.box (-71) (-25) 1024) (.box (-69) (-27) 1024) (.box (-69) (-25) 1024)) (.box (-33) (-15) 512) (.box (-33) (-13) 512)),by decide +kernel⟩

private theorem cover02p34 : Certified face02.2 face02.1 (-17) (-5) 256 :=
  ⟨(.split (.split (.box (-71) (-23) 1024) (.box (-71) (-21) 1024) (.box (-69) (-23) 1024) (.box (-69) (-21) 1024)) (.split (.box (-71) (-19) 1024) (.box (-71) (-17) 1024) (.box (-69) (-19) 1024) (.box (-69) (-17) 1024)) (.split (.box (-67) (-23) 1024) (.split (.box (-135) (-43) 2048) (.box (-135) (-41) 2048) (.box (-133) (-43) 2048) (.box (-133) (-41) 2048)) (.box (-65) (-23) 1024) (.split (.box (-131) (-43) 2048) (.box (-131) (-41) 2048) (.box (-129) (-43) 2048) (.box (-129) (-41) 2048))) (.split (.split (.box (-135) (-39) 2048) (.box (-135) (-37) 2048) (.box (-133) (-39) 2048) (.box (-133) (-37) 2048)) (.box (-67) (-17) 1024) (.split (.box (-131) (-39) 2048) (.box (-131) (-37) 2048) (.box (-129) (-39) 2048) (.box (-129) (-37) 2048)) (.box (-65) (-17) 1024))),by decide +kernel⟩

private theorem cover02d30 : Certified face02.2 face02.1 (-9) (-3) 128 :=
  merge (-9) (-3) 128 cover02p31 cover02p32 cover02p33 cover02p34

private theorem cover02p35 : Certified face02.2 face02.1 (-9) (-1) 128 :=
  ⟨(.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem cover02d27 : Certified face02.2 face02.1 (-5) (-1) 64 :=
  merge (-5) (-1) 64 cover02p28 cover02p29 cover02d30 cover02p35

private theorem cover02d23 : Certified face02.2 face02.1 (-3) (-1) 32 :=
  merge (-3) (-1) 32 cover02p24 cover02p25 cover02p26 cover02d27

private theorem cover02p36 : Certified face02.2 face02.1 (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem cover02p38 : Certified face02.2 face02.1 (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem cover02p41 : Certified face02.2 face02.1 (-15) (-7) 256 :=
  ⟨(.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)),by decide +kernel⟩

private theorem cover02p43 : Certified face02.2 face02.1 (-31) (-11) 512 :=
  ⟨(.split (.box (-63) (-23) 1024) (.split (.box (-127) (-43) 2048) (.box (-127) (-41) 2048) (.box (-125) (-43) 2048) (.box (-125) (-41) 2048)) (.box (-61) (-23) 1024) (.split (.box (-123) (-43) 2048) (.box (-123) (-41) 2048) (.box (-121) (-43) 2048) (.box (-121) (-41) 2048))),by decide +kernel⟩

private theorem cover02p44 : Certified face02.2 face02.1 (-31) (-9) 512 :=
  ⟨(.split (.split (.box (-127) (-39) 2048) (.box (-127) (-37) 2048) (.box (-125) (-39) 2048) (.box (-125) (-37) 2048)) (.box (-63) (-17) 1024) (.split (.split (.box (-247) (-79) 4096) (.box (-247) (-77) 4096) (.box (-245) (-79) 4096) (.box (-245) (-77) 4096)) (.split (.box (-247) (-75) 4096) (.box (-247) (-73) 4096) (.box (-245) (-75) 4096) (.box (-245) (-73) 4096)) (.split (.box (-243) (-79) 4096) (.box (-243) (-77) 4096) (.box (-241) (-79) 4096) (.box (-241) (-77) 4096)) (.split (.box (-243) (-75) 4096) (.box (-243) (-73) 4096) (.box (-241) (-75) 4096) (.box (-241) (-73) 4096))) (.split (.box (-123) (-35) 2048) (.box (-123) (-33) 2048) (.box (-121) (-35) 2048) (.box (-121) (-33) 2048))),by decide +kernel⟩

private theorem cover02p45 : Certified face02.2 face02.1 (-29) (-11) 512 :=
  ⟨(.split (.box (-59) (-23) 1024) (.split (.box (-119) (-43) 2048) (.box (-119) (-41) 2048) (.box (-117) (-43) 2048) (.box (-117) (-41) 2048)) (.box (-57) (-23) 1024) (.box (-57) (-21) 1024)),by decide +kernel⟩

private theorem cover02p47 : Certified face02.2 face02.1 (-59) (-19) 1024 :=
  ⟨(.split (.split (.box (-239) (-79) 4096) (.box (-239) (-77) 4096) (.box (-237) (-79) 4096) (.box (-237) (-77) 4096)) (.split (.box (-239) (-75) 4096) (.box (-239) (-73) 4096) (.box (-237) (-75) 4096) (.box (-237) (-73) 4096)) (.split (.box (-235) (-79) 4096) (.box (-235) (-77) 4096) (.box (-233) (-79) 4096) (.box (-233) (-77) 4096)) (.split (.split (.box (-471) (-151) 8192) (.box (-471) (-149) 8192) (.box (-469) (-151) 8192) (.box (-469) (-149) 8192)) (.split (.box (-471) (-147) 8192) (.box (-471) (-145) 8192) (.box (-469) (-147) 8192) (.box (-469) (-145) 8192)) (.split (.box (-467) (-151) 8192) (.box (-467) (-149) 8192) (.box (-465) (-151) 8192) (.box (-465) (-149) 8192)) (.split (.box (-467) (-147) 8192) (.box (-467) (-145) 8192) (.box (-465) (-147) 8192) (.box (-465) (-145) 8192)))),by decide +kernel⟩

private theorem cover02p48 : Certified face02.2 face02.1 (-59) (-17) 1024 :=
  ⟨(.split (.box (-119) (-35) 2048) (.box (-119) (-33) 2048) (.split (.box (-235) (-71) 4096) (.box (-235) (-69) 4096) (.box (-233) (-71) 4096) (.box (-233) (-69) 4096)) (.box (-117) (-33) 2048)),by decide +kernel⟩

private theorem cover02p50 : Certified face02.2 face02.1 (-115) (-39) 2048 :=
  ⟨(.box (-115) (-39) 2048),by decide +kernel⟩

private theorem cover02p51 : Certified face02.2 face02.1 (-115) (-37) 2048 :=
  ⟨(.split (.split (.box (-463) (-151) 8192) (.box (-463) (-149) 8192) (.box (-461) (-151) 8192) (.box (-461) (-149) 8192)) (.split (.box (-463) (-147) 8192) (.box (-463) (-145) 8192) (.box (-461) (-147) 8192) (.box (-461) (-145) 8192)) (.box (-229) (-75) 4096) (.split (.split (.box (-919) (-295) 16384) (.box (-919) (-293) 16384) (.box (-917) (-295) 16384) (.box (-917) (-293) 16384)) (.box (-459) (-145) 8192) (.split (.box (-915) (-295) 16384) (.box (-915) (-293) 16384) (.box (-913) (-295) 16384) (.box (-913) (-293) 16384)) (.box (-457) (-145) 8192))),by decide +kernel⟩

private theorem cover02p52 : Certified face02.2 face02.1 (-113) (-39) 2048 :=
  ⟨(.box (-113) (-39) 2048),by decide +kernel⟩

private theorem cover02p54 : Certified face02.2 face02.1 (-227) (-75) 4096 :=
  ⟨(.box (-227) (-75) 4096),by decide +kernel⟩

private theorem cover02p55 : Certified face02.2 face02.1 (-227) (-73) 4096 :=
  ⟨(.split (.box (-455) (-147) 8192) (.split (.box (-911) (-291) 16384) (.box (-911) (-289) 16384) (.box (-909) (-291) 16384) (.box (-909) (-289) 16384)) (.box (-453) (-147) 8192) (.split (.box (-907) (-291) 16384) (.box (-907) (-289) 16384) (.box (-905) (-291) 16384) (.split (.box (-1811) (-579) 32768) (.box (-1811) (-577) 32768) (.box (-1809) (-579) 32768) (.box (-1809) (-577) 32768)))),by decide +kernel⟩

private theorem cover02p56 : Certified face02.2 face02.1 (-225) (-75) 4096 :=
  ⟨(.box (-225) (-75) 4096),by decide +kernel⟩

private theorem cover02p57 : Certified face02.2 face02.1 (-225) (-73) 4096 :=
  ⟨(.split (.box (-451) (-147) 8192) (.split (.box (-903) (-291) 16384) (.split (.box (-1807) (-579) 32768) (.box (-1807) (-577) 32768) (.box (-1805) (-579) 32768) (.box (-1805) (-577) 32768)) (.box (-901) (-291) 16384) (.split (.box (-1803) (-579) 32768) (.box (-1803) (-577) 32768) (.box (-1801) (-579) 32768) (.box (-1801) (-577) 32768))) (.box (-449) (-147) 8192) (.split (.box (-899) (-291) 16384) (.split (.box (-1799) (-579) 32768) (.box (-1799) (-577) 32768) (.box (-1797) (-579) 32768) (.box (-1797) (-577) 32768)) (.box (-897) (-291) 16384) (.box (-897) (-289) 16384))),by decide +kernel⟩

private theorem cover02d53 : Certified face02.2 face02.1 (-113) (-37) 2048 :=
  merge (-113) (-37) 2048 cover02p54 cover02p55 cover02p56 cover02p57

private theorem cover02d49 : Certified face02.2 face02.1 (-57) (-19) 1024 :=
  merge (-57) (-19) 1024 cover02p50 cover02p51 cover02p52 cover02d53

private theorem cover02p59 : Certified face02.2 face02.1 (-115) (-35) 2048 :=
  ⟨(.split (.box (-231) (-71) 4096) (.box (-231) (-69) 4096) (.split (.box (-459) (-143) 8192) (.box (-459) (-141) 8192) (.box (-457) (-143) 8192) (.box (-457) (-141) 8192)) (.box (-229) (-69) 4096)),by decide +kernel⟩

private theorem cover02p60 : Certified face02.2 face02.1 (-115) (-33) 2048 :=
  ⟨(.box (-115) (-33) 2048),by decide +kernel⟩

private theorem cover02p62 : Certified face02.2 face02.1 (-227) (-71) 4096 :=
  ⟨(.split (.split (.box (-911) (-287) 16384) (.box (-911) (-285) 16384) (.box (-909) (-287) 16384) (.box (-909) (-285) 16384)) (.box (-455) (-141) 8192) (.split (.box (-907) (-287) 16384) (.box (-907) (-285) 16384) (.split (.box (-1811) (-575) 32768) (.box (-1811) (-573) 32768) (.box (-1809) (-575) 32768) (.box (-1809) (-573) 32768)) (.box (-905) (-285) 16384)) (.box (-453) (-141) 8192)),by decide +kernel⟩

private theorem cover02p63 : Certified face02.2 face02.1 (-227) (-69) 4096 :=
  ⟨(.box (-227) (-69) 4096),by decide +kernel⟩

private theorem cover02p65 : Certified face02.2 face02.1 (-451) (-143) 8192 :=
  ⟨(.split (.split (.box (-1807) (-575) 32768) (.box (-1807) (-573) 32768) (.box (-1805) (-575) 32768) (.box (-1805) (-573) 32768)) (.box (-903) (-285) 16384) (.split (.box (-1803) (-575) 32768) (.box (-1803) (-573) 32768) (.box (-1801) (-575) 32768) (.box (-1801) (-573) 32768)) (.box (-901) (-285) 16384)),by decide +kernel⟩

private theorem cover02p66 : Certified face02.2 face02.1 (-451) (-141) 8192 :=
  ⟨(.box (-451) (-141) 8192),by decide +kernel⟩

private theorem cover02p68 : Certified face02.2 face02.1 (-899) (-287) 16384 :=
  ⟨(.split (.split (.box (-3599) (-1151) 65536) (.box (-3599) (-1149) 65536) (.box (-3597) (-1151) 65536) (.box (-3597) (-1149) 65536)) (.split (.box (-3599) (-1147) 65536) (.box (-3599) (-1145) 65536) (.box (-3597) (-1147) 65536) (.box (-3597) (-1145) 65536)) (.split (.box (-3595) (-1151) 65536) (.box (-3595) (-1149) 65536) (.box (-3593) (-1151) 65536) (.box (-3593) (-1149) 65536)) (.split (.box (-3595) (-1147) 65536) (.box (-3595) (-1145) 65536) (.box (-3593) (-1147) 65536) (.box (-3593) (-1145) 65536))),by decide +kernel⟩

private theorem cover02p69 : Certified face02.2 face02.1 (-899) (-285) 16384 :=
  ⟨(.split (.box (-1799) (-571) 32768) (.box (-1799) (-569) 32768) (.box (-1797) (-571) 32768) (.box (-1797) (-569) 32768)),by decide +kernel⟩

private theorem cover02p70 : Certified face02.2 face02.1 (-897) (-287) 16384 :=
  ⟨(.split (.split (.box (-3591) (-1151) 65536) (.box (-3591) (-1149) 65536) (.box (-3589) (-1151) 65536) (.box (-3589) (-1149) 65536)) (.split (.box (-3591) (-1147) 65536) (.box (-3591) (-1145) 65536) (.box (-3589) (-1147) 65536) (.box (-3589) (-1145) 65536)) (.split (.box (-3587) (-1151) 65536) (.box (-3587) (-1149) 65536) (.box (-3585) (-1151) 65536) (.box (-3585) (-1149) 65536)) (.split (.split (.box (-7175) (-2295) 131072) (.box (-7175) (-2293) 131072) (.box (-7173) (-2295) 131072) (.box (-7173) (-2293) 131072)) (.split (.box (-7175) (-2291) 131072) (.box (-7175) (-2289) 131072) (.box (-7173) (-2291) 131072) (.box (-7173) (-2289) 131072)) (.split (.box (-7171) (-2295) 131072) (.box (-7171) (-2293) 131072) (.box (-7169) (-2295) 131072) (.box (-7169) (-2293) 131072)) (.split (.box (-7171) (-2291) 131072) (.box (-7171) (-2289) 131072) (.box (-7169) (-2291) 131072) (.box (-7169) (-2289) 131072)))),by decide +kernel⟩

private theorem cover02p71 : Certified face02.2 face02.1 (-897) (-285) 16384 :=
  ⟨(.split (.box (-1795) (-571) 32768) (.box (-1795) (-569) 32768) (.split (.box (-3587) (-1143) 65536) (.box (-3587) (-1141) 65536) (.box (-3585) (-1143) 65536) (.box (-3585) (-1141) 65536)) (.box (-1793) (-569) 32768)),by decide +kernel⟩

private theorem cover02d67 : Certified face02.2 face02.1 (-449) (-143) 8192 :=
  merge (-449) (-143) 8192 cover02p68 cover02p69 cover02p70 cover02p71

private theorem cover02p72 : Certified face02.2 face02.1 (-449) (-141) 8192 :=
  ⟨(.box (-449) (-141) 8192),by decide +kernel⟩

private theorem cover02d64 : Certified face02.2 face02.1 (-225) (-71) 4096 :=
  merge (-225) (-71) 4096 cover02p65 cover02p66 cover02d67 cover02p72

private theorem cover02p73 : Certified face02.2 face02.1 (-225) (-69) 4096 :=
  ⟨(.box (-225) (-69) 4096),by decide +kernel⟩

private theorem cover02d61 : Certified face02.2 face02.1 (-113) (-35) 2048 :=
  merge (-113) (-35) 2048 cover02p62 cover02p63 cover02d64 cover02p73

private theorem cover02p74 : Certified face02.2 face02.1 (-113) (-33) 2048 :=
  ⟨(.box (-113) (-33) 2048),by decide +kernel⟩

private theorem cover02d58 : Certified face02.2 face02.1 (-57) (-17) 1024 :=
  merge (-57) (-17) 1024 cover02p59 cover02p60 cover02d61 cover02p74

private theorem cover02d46 : Certified face02.2 face02.1 (-29) (-9) 512 :=
  merge (-29) (-9) 512 cover02p47 cover02p48 cover02d49 cover02d58

private theorem cover02d42 : Certified face02.2 face02.1 (-15) (-5) 256 :=
  merge (-15) (-5) 256 cover02p43 cover02p44 cover02p45 cover02d46

private theorem cover02p75 : Certified face02.2 face02.1 (-13) (-7) 256 :=
  ⟨(.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)),by decide +kernel⟩

private theorem cover02p77 : Certified face02.2 face02.1 (-27) (-11) 512 :=
  ⟨(.split (.box (-55) (-23) 1024) (.box (-55) (-21) 1024) (.box (-53) (-23) 1024) (.box (-53) (-21) 1024)),by decide +kernel⟩

private theorem cover02p79 : Certified face02.2 face02.1 (-55) (-19) 1024 :=
  ⟨(.split (.box (-111) (-39) 2048) (.split (.box (-223) (-75) 4096) (.split (.box (-447) (-147) 8192) (.split (.box (-895) (-291) 16384) (.box (-895) (-289) 16384) (.box (-893) (-291) 16384) (.box (-893) (-289) 16384)) (.box (-445) (-147) 8192) (.box (-445) (-145) 8192)) (.box (-221) (-75) 4096) (.split (.box (-443) (-147) 8192) (.box (-443) (-145) 8192) (.box (-441) (-147) 8192) (.box (-441) (-145) 8192))) (.box (-109) (-39) 2048) (.split (.box (-219) (-75) 4096) (.box (-219) (-73) 4096) (.box (-217) (-75) 4096) (.box (-217) (-73) 4096))),by decide +kernel⟩

private theorem cover02p84 : Certified face02.2 face02.1 (-895) (-287) 16384 :=
  ⟨(.split (.box (-1791) (-575) 32768) (.split (.split (.box (-7167) (-2295) 131072) (.box (-7167) (-2293) 131072) (.box (-7165) (-2295) 131072) (.box (-7165) (-2293) 131072)) (.split (.box (-7167) (-2291) 131072) (.box (-7167) (-2289) 131072) (.box (-7165) (-2291) 131072) (.box (-7165) (-2289) 131072)) (.box (-3581) (-1147) 65536) (.split (.box (-7163) (-2291) 131072) (.box (-7163) (-2289) 131072) (.box (-7161) (-2291) 131072) (.box (-7161) (-2289) 131072))) (.box (-1789) (-575) 32768) (.split (.box (-3579) (-1147) 65536) (.split (.box (-7159) (-2291) 131072) (.box (-7159) (-2289) 131072) (.box (-7157) (-2291) 131072) (.box (-7157) (-2289) 131072)) (.box (-3577) (-1147) 65536) (.split (.box (-7155) (-2291) 131072) (.split (.box (-14311) (-4579) 262144) (.box (-14311) (-4577) 262144) (.box (-14309) (-4579) 262144) (.box (-14309) (-4577) 262144)) (.box (-7153) (-2291) 131072) (.split (.box (-14307) (-4579) 262144) (.box (-14307) (-4577) 262144) (.box (-14305) (-4579) 262144) (.box (-14305) (-4577) 262144))))),by decide +kernel⟩

private theorem cover02p85 : Certified face02.2 face02.1 (-895) (-285) 16384 :=
  ⟨(.split (.split (.box (-3583) (-1143) 65536) (.box (-3583) (-1141) 65536) (.split (.box (-7163) (-2287) 131072) (.box (-7163) (-2285) 131072) (.box (-7161) (-2287) 131072) (.box (-7161) (-2285) 131072)) (.box (-3581) (-1141) 65536)) (.box (-1791) (-569) 32768) (.split (.split (.box (-7159) (-2287) 131072) (.box (-7159) (-2285) 131072) (.box (-7157) (-2287) 131072) (.box (-7157) (-2285) 131072)) (.box (-3579) (-1141) 65536) (.split (.split (.box (-14311) (-4575) 262144) (.box (-14311) (-4573) 262144) (.box (-14309) (-4575) 262144) (.box (-14309) (-4573) 262144)) (.box (-7155) (-2285) 131072) (.split (.box (-14307) (-4575) 262144) (.box (-14307) (-4573) 262144) (.box (-14305) (-4575) 262144) (.box (-14305) (-4573) 262144)) (.box (-7153) (-2285) 131072)) (.box (-3577) (-1141) 65536)) (.box (-1789) (-569) 32768)),by decide +kernel⟩

private theorem cover02p86 : Certified face02.2 face02.1 (-893) (-287) 16384 :=
  ⟨(.split (.box (-1787) (-575) 32768) (.split (.box (-3575) (-1147) 65536) (.split (.box (-7151) (-2291) 131072) (.split (.box (-14303) (-4579) 262144) (.box (-14303) (-4577) 262144) (.box (-14301) (-4579) 262144) (.box (-14301) (-4577) 262144)) (.box (-7149) (-2291) 131072) (.box (-7149) (-2289) 131072)) (.box (-3573) (-1147) 65536) (.split (.box (-7147) (-2291) 131072) (.box (-7147) (-2289) 131072) (.box (-7145) (-2291) 131072) (.box (-7145) (-2289) 131072))) (.box (-1785) (-575) 32768) (.split (.box (-3571) (-1147) 65536) (.box (-3571) (-1145) 65536) (.box (-3569) (-1147) 65536) (.box (-3569) (-1145) 65536))),by decide +kernel⟩

private theorem cover02p88 : Certified face02.2 face02.1 (-1787) (-571) 32768 :=
  ⟨(.split (.split (.split (.box (-14303) (-4575) 262144) (.box (-14303) (-4573) 262144) (.box (-14301) (-4575) 262144) (.box (-14301) (-4573) 262144)) (.box (-7151) (-2285) 131072) (.box (-7149) (-2287) 131072) (.box (-7149) (-2285) 131072)) (.box (-3575) (-1141) 65536) (.split (.split (.box (-14295) (-4575) 262144) (.box (-14295) (-4573) 262144) (.box (-14293) (-4575) 262144) (.box (-14293) (-4573) 262144)) (.split (.box (-14295) (-4571) 262144) (.box (-14295) (-4569) 262144) (.box (-14293) (-4571) 262144) (.box (-14293) (-4569) 262144)) (.split (.box (-14291) (-4575) 262144) (.box (-14291) (-4573) 262144) (.box (-14289) (-4575) 262144) (.box (-14289) (-4573) 262144)) (.split (.box (-14291) (-4571) 262144) (.box (-14291) (-4569) 262144) (.box (-14289) (-4571) 262144) (.box (-14289) (-4569) 262144))) (.split (.box (-7147) (-2283) 131072) (.box (-7147) (-2281) 131072) (.box (-7145) (-2283) 131072) (.box (-7145) (-2281) 131072))),by decide +kernel⟩

private theorem cover02p89 : Certified face02.2 face02.1 (-1787) (-569) 32768 :=
  ⟨(.box (-1787) (-569) 32768),by decide +kernel⟩

private theorem cover02p90 : Certified face02.2 face02.1 (-1785) (-571) 32768 :=
  ⟨(.split (.split (.split (.box (-14287) (-4575) 262144) (.box (-14287) (-4573) 262144) (.box (-14285) (-4575) 262144) (.box (-14285) (-4573) 262144)) (.split (.box (-14287) (-4571) 262144) (.box (-14287) (-4569) 262144) (.box (-14285) (-4571) 262144) (.box (-14285) (-4569) 262144)) (.box (-7141) (-2287) 131072) (.box (-7141) (-2285) 131072)) (.split (.box (-7143) (-2283) 131072) (.box (-7143) (-2281) 131072) (.box (-7141) (-2283) 131072) (.box (-7141) (-2281) 131072)) (.split (.box (-7139) (-2287) 131072) (.box (-7139) (-2285) 131072) (.box (-7137) (-2287) 131072) (.box (-7137) (-2285) 131072)) (.split (.box (-7139) (-2283) 131072) (.box (-7139) (-2281) 131072) (.box (-7137) (-2283) 131072) (.box (-7137) (-2281) 131072))),by decide +kernel⟩

private theorem cover02p91 : Certified face02.2 face02.1 (-1785) (-569) 32768 :=
  ⟨(.box (-1785) (-569) 32768),by decide +kernel⟩

private theorem cover02d87 : Certified face02.2 face02.1 (-893) (-285) 16384 :=
  merge (-893) (-285) 16384 cover02p88 cover02p89 cover02p90 cover02p91

private theorem cover02d83 : Certified face02.2 face02.1 (-447) (-143) 8192 :=
  merge (-447) (-143) 8192 cover02p84 cover02p85 cover02p86 cover02d87

private theorem cover02p92 : Certified face02.2 face02.1 (-447) (-141) 8192 :=
  ⟨(.split (.box (-895) (-283) 16384) (.box (-895) (-281) 16384) (.box (-893) (-283) 16384) (.box (-893) (-281) 16384)),by decide +kernel⟩

private theorem cover02p94 : Certified face02.2 face02.1 (-891) (-287) 16384 :=
  ⟨(.split (.box (-1783) (-575) 32768) (.box (-1783) (-573) 32768) (.box (-1781) (-575) 32768) (.box (-1781) (-573) 32768)),by decide +kernel⟩

private theorem cover02p95 : Certified face02.2 face02.1 (-891) (-285) 16384 :=
  ⟨(.split (.split (.split (.box (-7135) (-2287) 131072) (.box (-7135) (-2285) 131072) (.box (-7133) (-2287) 131072) (.box (-7133) (-2285) 131072)) (.split (.box (-7135) (-2283) 131072) (.box (-7135) (-2281) 131072) (.box (-7133) (-2283) 131072) (.box (-7133) (-2281) 131072)) (.split (.box (-7131) (-2287) 131072) (.box (-7131) (-2285) 131072) (.box (-7129) (-2287) 131072) (.box (-7129) (-2285) 131072)) (.split (.box (-7131) (-2283) 131072) (.box (-7131) (-2281) 131072) (.box (-7129) (-2283) 131072) (.box (-7129) (-2281) 131072))) (.split (.box (-3567) (-1139) 65536) (.box (-3567) (-1137) 65536) (.box (-3565) (-1139) 65536) (.box (-3565) (-1137) 65536)) (.split (.box (-3563) (-1143) 65536) (.box (-3563) (-1141) 65536) (.box (-3561) (-1143) 65536) (.box (-3561) (-1141) 65536)) (.split (.box (-3563) (-1139) 65536) (.box (-3563) (-1137) 65536) (.box (-3561) (-1139) 65536) (.box (-3561) (-1137) 65536))),by decide +kernel⟩

private theorem cover02p96 : Certified face02.2 face02.1 (-889) (-287) 16384 :=
  ⟨(.split (.box (-1779) (-575) 32768) (.box (-1779) (-573) 32768) (.box (-1777) (-575) 32768) (.box (-1777) (-573) 32768)),by decide +kernel⟩

private theorem cover02p97 : Certified face02.2 face02.1 (-889) (-285) 16384 :=
  ⟨(.split (.split (.box (-3559) (-1143) 65536) (.box (-3559) (-1141) 65536) (.box (-3557) (-1143) 65536) (.box (-3557) (-1141) 65536)) (.split (.box (-3559) (-1139) 65536) (.box (-3559) (-1137) 65536) (.box (-3557) (-1139) 65536) (.box (-3557) (-1137) 65536)) (.split (.box (-3555) (-1143) 65536) (.box (-3555) (-1141) 65536) (.box (-3553) (-1143) 65536) (.box (-3553) (-1141) 65536)) (.split (.box (-3555) (-1139) 65536) (.box (-3555) (-1137) 65536) (.box (-3553) (-1139) 65536) (.box (-3553) (-1137) 65536))),by decide +kernel⟩

private theorem cover02d93 : Certified face02.2 face02.1 (-445) (-143) 8192 :=
  merge (-445) (-143) 8192 cover02p94 cover02p95 cover02p96 cover02p97

private theorem cover02p98 : Certified face02.2 face02.1 (-445) (-141) 8192 :=
  ⟨(.split (.box (-891) (-283) 16384) (.box (-891) (-281) 16384) (.split (.box (-1779) (-567) 32768) (.box (-1779) (-565) 32768) (.box (-1777) (-567) 32768) (.box (-1777) (-565) 32768)) (.box (-889) (-281) 16384)),by decide +kernel⟩

private theorem cover02d82 : Certified face02.2 face02.1 (-223) (-71) 4096 :=
  merge (-223) (-71) 4096 cover02d83 cover02p92 cover02d93 cover02p98

private theorem cover02p99 : Certified face02.2 face02.1 (-223) (-69) 4096 :=
  ⟨(.box (-223) (-69) 4096),by decide +kernel⟩

private theorem cover02p101 : Certified face02.2 face02.1 (-443) (-143) 8192 :=
  ⟨(.split (.box (-887) (-287) 16384) (.split (.box (-1775) (-571) 32768) (.box (-1775) (-569) 32768) (.box (-1773) (-571) 32768) (.box (-1773) (-569) 32768)) (.box (-885) (-287) 16384) (.split (.box (-1771) (-571) 32768) (.box (-1771) (-569) 32768) (.box (-1769) (-571) 32768) (.box (-1769) (-569) 32768))),by decide +kernel⟩

private theorem cover02p102 : Certified face02.2 face02.1 (-443) (-141) 8192 :=
  ⟨(.split (.split (.box (-1775) (-567) 32768) (.box (-1775) (-565) 32768) (.box (-1773) (-567) 32768) (.box (-1773) (-565) 32768)) (.box (-887) (-281) 16384) (.split (.box (-1771) (-567) 32768) (.box (-1771) (-565) 32768) (.box (-1769) (-567) 32768) (.box (-1769) (-565) 32768)) (.box (-885) (-281) 16384)),by decide +kernel⟩

private theorem cover02p103 : Certified face02.2 face02.1 (-441) (-143) 8192 :=
  ⟨(.split (.box (-883) (-287) 16384) (.split (.box (-1767) (-571) 32768) (.box (-1767) (-569) 32768) (.box (-1765) (-571) 32768) (.box (-1765) (-569) 32768)) (.box (-881) (-287) 16384) (.box (-881) (-285) 16384)),by decide +kernel⟩

private theorem cover02p104 : Certified face02.2 face02.1 (-441) (-141) 8192 :=
  ⟨(.split (.split (.box (-1767) (-567) 32768) (.box (-1767) (-565) 32768) (.box (-1765) (-567) 32768) (.box (-1765) (-565) 32768)) (.box (-883) (-281) 16384) (.box (-881) (-283) 16384) (.box (-881) (-281) 16384)),by decide +kernel⟩

private theorem cover02d100 : Certified face02.2 face02.1 (-221) (-71) 4096 :=
  merge (-221) (-71) 4096 cover02p101 cover02p102 cover02p103 cover02p104

private theorem cover02p105 : Certified face02.2 face02.1 (-221) (-69) 4096 :=
  ⟨(.split (.box (-443) (-139) 8192) (.box (-443) (-137) 8192) (.box (-441) (-139) 8192) (.box (-441) (-137) 8192)),by decide +kernel⟩

private theorem cover02d81 : Certified face02.2 face02.1 (-111) (-35) 2048 :=
  merge (-111) (-35) 2048 cover02d82 cover02p99 cover02d100 cover02p105

private theorem cover02p106 : Certified face02.2 face02.1 (-111) (-33) 2048 :=
  ⟨(.box (-111) (-33) 2048),by decide +kernel⟩

private theorem cover02p108 : Certified face02.2 face02.1 (-219) (-71) 4096 :=
  ⟨(.split (.split (.box (-879) (-287) 16384) (.box (-879) (-285) 16384) (.box (-877) (-287) 16384) (.box (-877) (-285) 16384)) (.split (.box (-879) (-283) 16384) (.box (-879) (-281) 16384) (.box (-877) (-283) 16384) (.box (-877) (-281) 16384)) (.box (-437) (-143) 8192) (.split (.box (-875) (-283) 16384) (.box (-875) (-281) 16384) (.box (-873) (-283) 16384) (.box (-873) (-281) 16384))),by decide +kernel⟩

private theorem cover02p109 : Certified face02.2 face02.1 (-219) (-69) 4096 :=
  ⟨(.split (.box (-439) (-139) 8192) (.box (-439) (-137) 8192) (.split (.box (-875) (-279) 16384) (.box (-875) (-277) 16384) (.box (-873) (-279) 16384) (.box (-873) (-277) 16384)) (.box (-437) (-137) 8192)),by decide +kernel⟩

private theorem cover02p110 : Certified face02.2 face02.1 (-217) (-71) 4096 :=
  ⟨(.split (.box (-435) (-143) 8192) (.split (.box (-871) (-283) 16384) (.box (-871) (-281) 16384) (.box (-869) (-283) 16384) (.box (-869) (-281) 16384)) (.box (-433) (-143) 8192) (.box (-433) (-141) 8192)),by decide +kernel⟩

private theorem cover02p111 : Certified face02.2 face02.1 (-217) (-69) 4096 :=
  ⟨(.split (.split (.box (-871) (-279) 16384) (.box (-871) (-277) 16384) (.box (-869) (-279) 16384) (.box (-869) (-277) 16384)) (.box (-435) (-137) 8192) (.box (-433) (-139) 8192) (.box (-433) (-137) 8192)),by decide +kernel⟩

private theorem cover02d107 : Certified face02.2 face02.1 (-109) (-35) 2048 :=
  merge (-109) (-35) 2048 cover02p108 cover02p109 cover02p110 cover02p111

private theorem cover02p112 : Certified face02.2 face02.1 (-109) (-33) 2048 :=
  ⟨(.split (.box (-219) (-67) 4096) (.box (-219) (-65) 4096) (.box (-217) (-67) 4096) (.box (-217) (-65) 4096)),by decide +kernel⟩

private theorem cover02d80 : Certified face02.2 face02.1 (-55) (-17) 1024 :=
  merge (-55) (-17) 1024 cover02d81 cover02p106 cover02d107 cover02p112

private theorem cover02p113 : Certified face02.2 face02.1 (-53) (-19) 1024 :=
  ⟨(.split (.box (-107) (-39) 2048) (.box (-107) (-37) 2048) (.box (-105) (-39) 2048) (.box (-105) (-37) 2048)),by decide +kernel⟩

private theorem cover02p114 : Certified face02.2 face02.1 (-53) (-17) 1024 :=
  ⟨(.split (.split (.split (.box (-431) (-143) 8192) (.box (-431) (-141) 8192) (.box (-429) (-143) 8192) (.box (-429) (-141) 8192)) (.split (.box (-431) (-139) 8192) (.box (-431) (-137) 8192) (.box (-429) (-139) 8192) (.box (-429) (-137) 8192)) (.split (.box (-427) (-143) 8192) (.box (-427) (-141) 8192) (.box (-425) (-143) 8192) (.box (-425) (-141) 8192)) (.split (.box (-427) (-139) 8192) (.box (-427) (-137) 8192) (.box (-425) (-139) 8192) (.box (-425) (-137) 8192))) (.split (.box (-215) (-67) 4096) (.box (-215) (-65) 4096) (.box (-213) (-67) 4096) (.box (-213) (-65) 4096)) (.split (.box (-211) (-71) 4096) (.box (-211) (-69) 4096) (.box (-209) (-71) 4096) (.box (-209) (-69) 4096)) (.split (.box (-211) (-67) 4096) (.box (-211) (-65) 4096) (.box (-209) (-67) 4096) (.box (-209) (-65) 4096))),by decide +kernel⟩

private theorem cover02d78 : Certified face02.2 face02.1 (-27) (-9) 512 :=
  merge (-27) (-9) 512 cover02p79 cover02d80 cover02p113 cover02p114

private theorem cover02p115 : Certified face02.2 face02.1 (-25) (-11) 512 :=
  ⟨(.split (.box (-51) (-23) 1024) (.box (-51) (-21) 1024) (.box (-49) (-23) 1024) (.box (-49) (-21) 1024)),by decide +kernel⟩

private theorem cover02p116 : Certified face02.2 face02.1 (-25) (-9) 512 :=
  ⟨(.split (.split (.box (-103) (-39) 2048) (.box (-103) (-37) 2048) (.box (-101) (-39) 2048) (.box (-101) (-37) 2048)) (.split (.split (.box (-207) (-71) 4096) (.box (-207) (-69) 4096) (.box (-205) (-71) 4096) (.box (-205) (-69) 4096)) (.split (.box (-207) (-67) 4096) (.box (-207) (-65) 4096) (.box (-205) (-67) 4096) (.box (-205) (-65) 4096)) (.split (.box (-203) (-71) 4096) (.box (-203) (-69) 4096) (.box (-201) (-71) 4096) (.box (-201) (-69) 4096)) (.split (.box (-203) (-67) 4096) (.box (-203) (-65) 4096) (.box (-201) (-67) 4096) (.box (-201) (-65) 4096))) (.box (-49) (-19) 1024) (.split (.box (-99) (-35) 2048) (.box (-99) (-33) 2048) (.box (-97) (-35) 2048) (.box (-97) (-33) 2048))),by decide +kernel⟩

private theorem cover02d76 : Certified face02.2 face02.1 (-13) (-5) 256 :=
  merge (-13) (-5) 256 cover02p77 cover02d78 cover02p115 cover02p116

private theorem cover02d40 : Certified face02.2 face02.1 (-7) (-3) 128 :=
  merge (-7) (-3) 128 cover02p41 cover02d42 cover02p75 cover02d76

private theorem cover02p117 : Certified face02.2 face02.1 (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.split (.box (-59) (-15) 1024) (.box (-59) (-13) 1024) (.box (-57) (-15) 1024) (.box (-57) (-13) 1024)) (.box (-29) (-5) 512)) (.box (-15) (-1) 256) (.split (.split (.box (-55) (-15) 1024) (.box (-55) (-13) 1024) (.box (-53) (-15) 1024) (.box (-53) (-13) 1024)) (.box (-27) (-5) 512) (.split (.split (.box (-103) (-31) 2048) (.box (-103) (-29) 2048) (.box (-101) (-31) 2048) (.box (-101) (-29) 2048)) (.box (-51) (-13) 1024) (.split (.box (-99) (-31) 2048) (.box (-99) (-29) 2048) (.box (-97) (-31) 2048) (.box (-97) (-29) 2048)) (.box (-49) (-13) 1024)) (.box (-25) (-5) 512)) (.box (-13) (-1) 256)),by decide +kernel⟩

private theorem cover02p119 : Certified face02.2 face02.1 (-11) (-7) 256 :=
  ⟨(.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)),by decide +kernel⟩

private theorem cover02p120 : Certified face02.2 face02.1 (-11) (-5) 256 :=
  ⟨(.split (.box (-23) (-11) 512) (.split (.box (-47) (-19) 1024) (.split (.box (-95) (-35) 2048) (.box (-95) (-33) 2048) (.box (-93) (-35) 2048) (.box (-93) (-33) 2048)) (.box (-45) (-19) 1024) (.split (.box (-91) (-35) 2048) (.box (-91) (-33) 2048) (.box (-89) (-35) 2048) (.box (-89) (-33) 2048))) (.box (-21) (-11) 512) (.split (.box (-43) (-19) 1024) (.split (.box (-87) (-35) 2048) (.box (-87) (-33) 2048) (.box (-85) (-35) 2048) (.box (-85) (-33) 2048)) (.box (-41) (-19) 1024) (.box (-41) (-17) 1024))),by decide +kernel⟩

private theorem cover02p121 : Certified face02.2 face02.1 (-9) (-7) 256 :=
  ⟨(.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)),by decide +kernel⟩

private theorem cover02p122 : Certified face02.2 face02.1 (-9) (-5) 256 :=
  ⟨(.split (.box (-19) (-11) 512) (.split (.box (-39) (-19) 1024) (.box (-39) (-17) 1024) (.box (-37) (-19) 1024) (.box (-37) (-17) 1024)) (.box (-17) (-11) 512) (.split (.box (-35) (-19) 1024) (.box (-35) (-17) 1024) (.box (-33) (-19) 1024) (.box (-33) (-17) 1024))),by decide +kernel⟩

private theorem cover02d118 : Certified face02.2 face02.1 (-5) (-3) 128 :=
  merge (-5) (-3) 128 cover02p119 cover02p120 cover02p121 cover02p122

private theorem cover02p124 : Certified face02.2 face02.1 (-11) (-3) 256 :=
  ⟨(.split (.split (.split (.box (-95) (-31) 2048) (.box (-95) (-29) 2048) (.box (-93) (-31) 2048) (.box (-93) (-29) 2048)) (.box (-47) (-13) 1024) (.split (.box (-91) (-31) 2048) (.box (-91) (-29) 2048) (.box (-89) (-31) 2048) (.box (-89) (-29) 2048)) (.box (-45) (-13) 1024)) (.box (-23) (-5) 512) (.split (.box (-43) (-15) 1024) (.box (-43) (-13) 1024) (.split (.box (-83) (-31) 2048) (.box (-83) (-29) 2048) (.box (-81) (-31) 2048) (.box (-81) (-29) 2048)) (.box (-41) (-13) 1024)) (.box (-21) (-5) 512)),by decide +kernel⟩

private theorem cover02p125 : Certified face02.2 face02.1 (-11) (-1) 256 :=
  ⟨(.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)),by decide +kernel⟩

private theorem cover02p126 : Certified face02.2 face02.1 (-9) (-3) 256 :=
  ⟨(.split (.split (.split (.box (-79) (-31) 2048) (.box (-79) (-29) 2048) (.box (-77) (-31) 2048) (.box (-77) (-29) 2048)) (.box (-39) (-13) 1024) (.split (.box (-75) (-31) 2048) (.box (-75) (-29) 2048) (.box (-73) (-31) 2048) (.box (-73) (-29) 2048)) (.box (-37) (-13) 1024)) (.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.box (-37) (-11) 1024) (.box (-37) (-9) 1024)) (.split (.split (.box (-71) (-31) 2048) (.box (-71) (-29) 2048) (.box (-69) (-31) 2048) (.box (-69) (-29) 2048)) (.box (-35) (-13) 1024) (.box (-33) (-15) 1024) (.box (-33) (-13) 1024)) (.split (.box (-35) (-11) 1024) (.box (-35) (-9) 1024) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))),by decide +kernel⟩

private theorem cover02p127 : Certified face02.2 face02.1 (-9) (-1) 256 :=
  ⟨(.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem cover02d123 : Certified face02.2 face02.1 (-5) (-1) 128 :=
  merge (-5) (-1) 128 cover02p124 cover02p125 cover02p126 cover02p127

private theorem cover02d39 : Certified face02.2 face02.1 (-3) (-1) 64 :=
  merge (-3) (-1) 64 cover02d40 cover02p117 cover02d118 cover02d123

private theorem cover02p128 : Certified face02.2 face02.1 (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem cover02p130 : Certified face02.2 face02.1 (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.split (.box (-31) (-19) 1024) (.box (-31) (-17) 1024) (.box (-29) (-19) 1024) (.box (-29) (-17) 1024)) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem cover02p132 : Certified face02.2 face02.1 (-7) (-3) 256 :=
  ⟨(.split (.split (.box (-31) (-15) 1024) (.split (.box (-63) (-27) 2048) (.box (-63) (-25) 2048) (.box (-61) (-27) 2048) (.box (-61) (-25) 2048)) (.box (-29) (-15) 1024) (.split (.box (-59) (-27) 2048) (.box (-59) (-25) 2048) (.box (-57) (-27) 2048) (.box (-57) (-25) 2048))) (.split (.box (-31) (-11) 1024) (.box (-31) (-9) 1024) (.box (-29) (-11) 1024) (.box (-29) (-9) 1024)) (.split (.box (-27) (-15) 1024) (.split (.box (-55) (-27) 2048) (.box (-55) (-25) 2048) (.box (-53) (-27) 2048) (.box (-53) (-25) 2048)) (.box (-25) (-15) 1024) (.split (.box (-51) (-27) 2048) (.box (-51) (-25) 2048) (.box (-49) (-27) 2048) (.box (-49) (-25) 2048))) (.split (.box (-27) (-11) 1024) (.box (-27) (-9) 1024) (.split (.box (-51) (-23) 2048) (.box (-51) (-21) 2048) (.box (-49) (-23) 2048) (.box (-49) (-21) 2048)) (.box (-25) (-9) 1024))),by decide +kernel⟩

private theorem cover02p133 : Certified face02.2 face02.1 (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.box (-13) (-3) 512) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem cover02p135 : Certified face02.2 face02.1 (-11) (-7) 512 :=
  ⟨(.split (.box (-23) (-15) 1024) (.box (-23) (-13) 1024) (.box (-21) (-15) 1024) (.box (-21) (-13) 1024)),by decide +kernel⟩

private theorem cover02p136 : Certified face02.2 face02.1 (-11) (-5) 512 :=
  ⟨(.split (.split (.box (-47) (-23) 2048) (.box (-47) (-21) 2048) (.box (-45) (-23) 2048) (.box (-45) (-21) 2048)) (.split (.box (-47) (-19) 2048) (.box (-47) (-17) 2048) (.box (-45) (-19) 2048) (.box (-45) (-17) 2048)) (.split (.box (-43) (-23) 2048) (.box (-43) (-21) 2048) (.box (-41) (-23) 2048) (.box (-41) (-21) 2048)) (.split (.box (-43) (-19) 2048) (.box (-43) (-17) 2048) (.box (-41) (-19) 2048) (.box (-41) (-17) 2048))),by decide +kernel⟩

private theorem cover02p137 : Certified face02.2 face02.1 (-9) (-7) 512 :=
  ⟨(.split (.box (-19) (-15) 1024) (.box (-19) (-13) 1024) (.box (-17) (-15) 1024) (.box (-17) (-13) 1024)),by decide +kernel⟩

private theorem cover02p138 : Certified face02.2 face02.1 (-9) (-5) 512 :=
  ⟨(.split (.split (.box (-39) (-23) 2048) (.box (-39) (-21) 2048) (.box (-37) (-23) 2048) (.box (-37) (-21) 2048)) (.split (.box (-39) (-19) 2048) (.box (-39) (-17) 2048) (.split (.box (-75) (-39) 4096) (.box (-75) (-37) 4096) (.box (-73) (-39) 4096) (.box (-73) (-37) 4096)) (.box (-37) (-17) 2048)) (.split (.box (-35) (-23) 2048) (.box (-35) (-21) 2048) (.box (-33) (-23) 2048) (.box (-33) (-21) 2048)) (.split (.split (.box (-71) (-39) 4096) (.box (-71) (-37) 4096) (.box (-69) (-39) 4096) (.box (-69) (-37) 4096)) (.split (.box (-71) (-35) 4096) (.box (-71) (-33) 4096) (.box (-69) (-35) 4096) (.box (-69) (-33) 4096)) (.split (.box (-67) (-39) 4096) (.box (-67) (-37) 4096) (.box (-65) (-39) 4096) (.box (-65) (-37) 4096)) (.box (-33) (-17) 2048))),by decide +kernel⟩

private theorem cover02d134 : Certified face02.2 face02.1 (-5) (-3) 256 :=
  merge (-5) (-3) 256 cover02p135 cover02p136 cover02p137 cover02p138

private theorem cover02p139 : Certified face02.2 face02.1 (-5) (-1) 256 :=
  ⟨(.split (.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)) (.box (-11) (-1) 512) (.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.split (.box (-35) (-15) 2048) (.box (-35) (-13) 2048) (.box (-33) (-15) 2048) (.box (-33) (-13) 2048)) (.box (-17) (-5) 1024)) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem cover02d131 : Certified face02.2 face02.1 (-3) (-1) 128 :=
  merge (-3) (-1) 128 cover02p132 cover02p133 cover02d134 cover02p139

private theorem cover02p140 : Certified face02.2 face02.1 (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.split (.box (-15) (-19) 1024) (.box (-15) (-17) 1024) (.box (-13) (-19) 1024) (.box (-13) (-17) 1024)) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem cover02p142 : Certified face02.2 face02.1 (-3) (-3) 256 :=
  ⟨(.split (.split (.box (-15) (-15) 1024) (.box (-15) (-13) 1024) (.box (-13) (-15) 1024) (.box (-13) (-13) 1024)) (.split (.box (-15) (-11) 1024) (.split (.box (-31) (-19) 2048) (.box (-31) (-17) 2048) (.box (-29) (-19) 2048) (.box (-29) (-17) 2048)) (.box (-13) (-11) 1024) (.split (.box (-27) (-19) 2048) (.box (-27) (-17) 2048) (.box (-25) (-19) 2048) (.box (-25) (-17) 2048))) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem cover02p144 : Certified face02.2 face02.1 (-7) (-3) 512 :=
  ⟨(.split (.split (.box (-31) (-15) 2048) (.box (-31) (-13) 2048) (.box (-29) (-15) 2048) (.box (-29) (-13) 2048)) (.box (-15) (-5) 1024) (.split (.box (-27) (-15) 2048) (.box (-27) (-13) 2048) (.box (-25) (-15) 2048) (.box (-25) (-13) 2048)) (.split (.box (-27) (-11) 2048) (.box (-27) (-9) 2048) (.box (-25) (-11) 2048) (.box (-25) (-9) 2048))),by decide +kernel⟩

private theorem cover02p145 : Certified face02.2 face02.1 (-7) (-1) 512 :=
  ⟨(.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)),by decide +kernel⟩

private theorem cover02p146 : Certified face02.2 face02.1 (-5) (-3) 512 :=
  ⟨(.split (.split (.box (-23) (-15) 2048) (.box (-23) (-13) 2048) (.box (-21) (-15) 2048) (.box (-21) (-13) 2048)) (.split (.box (-23) (-11) 2048) (.box (-23) (-9) 2048) (.box (-21) (-11) 2048) (.box (-21) (-9) 2048)) (.box (-9) (-7) 1024) (.split (.box (-19) (-11) 2048) (.box (-19) (-9) 2048) (.box (-17) (-11) 2048) (.box (-17) (-9) 2048))),by decide +kernel⟩

private theorem cover02p147 : Certified face02.2 face02.1 (-5) (-1) 512 :=
  ⟨(.split (.split (.box (-23) (-7) 2048) (.box (-23) (-5) 2048) (.box (-21) (-7) 2048) (.box (-21) (-5) 2048)) (.box (-11) (-1) 1024) (.split (.box (-19) (-7) 2048) (.box (-19) (-5) 2048) (.box (-17) (-7) 2048) (.box (-17) (-5) 2048)) (.split (.box (-19) (-3) 2048) (.box (-19) (-1) 2048) (.box (-17) (-3) 2048) (.box (-17) (-1) 2048))),by decide +kernel⟩

private theorem cover02d143 : Certified face02.2 face02.1 (-3) (-1) 256 :=
  merge (-3) (-1) 256 cover02p144 cover02p145 cover02p146 cover02p147

private theorem cover02p148 : Certified face02.2 face02.1 (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem cover02p150 : Certified face02.2 face02.1 (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.split (.box (-15) (-11) 2048) (.box (-15) (-9) 2048) (.box (-13) (-11) 2048) (.box (-13) (-9) 2048)) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem cover02p152 : Certified face02.2 face02.1 (-7) (-3) 1024 :=
  ⟨(.split (.box (-15) (-7) 2048) (.box (-15) (-5) 2048) (.split (.box (-27) (-15) 4096) (.box (-27) (-13) 4096) (.box (-25) (-15) 4096) (.box (-25) (-13) 4096)) (.split (.box (-27) (-11) 4096) (.box (-27) (-9) 4096) (.box (-25) (-11) 4096) (.box (-25) (-9) 4096))),by decide +kernel⟩

private theorem cover02p153 : Certified face02.2 face02.1 (-7) (-1) 1024 :=
  ⟨(.split (.box (-15) (-3) 2048) (.box (-15) (-1) 2048) (.split (.box (-27) (-7) 4096) (.box (-27) (-5) 4096) (.box (-25) (-7) 4096) (.box (-25) (-5) 4096)) (.box (-13) (-1) 2048)),by decide +kernel⟩

private theorem cover02p154 : Certified face02.2 face02.1 (-5) (-3) 1024 :=
  ⟨(.split (.box (-11) (-7) 2048) (.split (.box (-23) (-11) 4096) (.box (-23) (-9) 4096) (.box (-21) (-11) 4096) (.split (.box (-43) (-19) 8192) (.box (-43) (-17) 8192) (.box (-41) (-19) 8192) (.box (-41) (-17) 8192))) (.box (-9) (-7) 2048) (.split (.box (-19) (-11) 4096) (.split (.box (-39) (-19) 8192) (.box (-39) (-17) 8192) (.box (-37) (-19) 8192) (.box (-37) (-17) 8192)) (.box (-17) (-11) 4096) (.box (-17) (-9) 4096))),by decide +kernel⟩

private theorem cover02p156 : Certified face02.2 face02.1 (-11) (-3) 2048 :=
  ⟨(.split (.box (-23) (-7) 4096) (.box (-23) (-5) 4096) (.split (.box (-43) (-15) 8192) (.box (-43) (-13) 8192) (.box (-41) (-15) 8192) (.box (-41) (-13) 8192)) (.box (-21) (-5) 4096)),by decide +kernel⟩

private theorem cover02p157 : Certified face02.2 face02.1 (-11) (-1) 2048 :=
  ⟨(.split (.box (-23) (-3) 4096) (.box (-23) (-1) 4096) (.box (-21) (-3) 4096) (.box (-21) (-1) 4096)),by decide +kernel⟩

private theorem cover02p159 : Certified face02.2 face02.1 (-19) (-7) 4096 :=
  ⟨(.split (.box (-39) (-15) 8192) (.box (-39) (-13) 8192) (.split (.box (-75) (-31) 16384) (.box (-75) (-29) 16384) (.box (-73) (-31) 16384) (.box (-73) (-29) 16384)) (.split (.box (-75) (-27) 16384) (.box (-75) (-25) 16384) (.box (-73) (-27) 16384) (.box (-73) (-25) 16384))),by decide +kernel⟩

private theorem cover02p160 : Certified face02.2 face02.1 (-19) (-5) 4096 :=
  ⟨(.split (.box (-39) (-11) 8192) (.box (-39) (-9) 8192) (.box (-37) (-11) 8192) (.box (-37) (-9) 8192)),by decide +kernel⟩

private theorem cover02p161 : Certified face02.2 face02.1 (-17) (-7) 4096 :=
  ⟨(.split (.box (-35) (-15) 8192) (.split (.box (-71) (-27) 16384) (.split (.box (-143) (-51) 32768) (.box (-143) (-49) 32768) (.box (-141) (-51) 32768) (.box (-141) (-49) 32768)) (.box (-69) (-27) 16384) (.split (.box (-139) (-51) 32768) (.box (-139) (-49) 32768) (.box (-137) (-51) 32768) (.box (-137) (-49) 32768))) (.box (-33) (-15) 8192) (.split (.box (-67) (-27) 16384) (.box (-67) (-25) 16384) (.box (-65) (-27) 16384) (.box (-65) (-25) 16384))),by decide +kernel⟩

private theorem cover02p162 : Certified face02.2 face02.1 (-17) (-5) 4096 :=
  ⟨(.split (.split (.box (-71) (-23) 16384) (.box (-71) (-21) 16384) (.split (.box (-139) (-47) 32768) (.box (-139) (-45) 32768) (.box (-137) (-47) 32768) (.box (-137) (-45) 32768)) (.split (.box (-139) (-43) 32768) (.box (-139) (-41) 32768) (.box (-137) (-43) 32768) (.box (-137) (-41) 32768))) (.split (.box (-71) (-19) 16384) (.box (-71) (-17) 16384) (.box (-69) (-19) 16384) (.box (-69) (-17) 16384)) (.split (.split (.box (-135) (-47) 32768) (.box (-135) (-45) 32768) (.box (-133) (-47) 32768) (.box (-133) (-45) 32768)) (.split (.box (-135) (-43) 32768) (.box (-135) (-41) 32768) (.box (-133) (-43) 32768) (.box (-133) (-41) 32768)) (.box (-65) (-23) 16384) (.box (-65) (-21) 16384)) (.split (.box (-67) (-19) 16384) (.box (-67) (-17) 16384) (.box (-65) (-19) 16384) (.box (-65) (-17) 16384))),by decide +kernel⟩

private theorem cover02d158 : Certified face02.2 face02.1 (-9) (-3) 2048 :=
  merge (-9) (-3) 2048 cover02p159 cover02p160 cover02p161 cover02p162

private theorem cover02p163 : Certified face02.2 face02.1 (-9) (-1) 2048 :=
  ⟨(.split (.box (-19) (-3) 4096) (.box (-19) (-1) 4096) (.split (.box (-35) (-7) 8192) (.box (-35) (-5) 8192) (.box (-33) (-7) 8192) (.box (-33) (-5) 8192)) (.split (.box (-35) (-3) 8192) (.box (-35) (-1) 8192) (.box (-33) (-3) 8192) (.box (-33) (-1) 8192))),by decide +kernel⟩

private theorem cover02d155 : Certified face02.2 face02.1 (-5) (-1) 1024 :=
  merge (-5) (-1) 1024 cover02p156 cover02p157 cover02d158 cover02p163

private theorem cover02d151 : Certified face02.2 face02.1 (-3) (-1) 512 :=
  merge (-3) (-1) 512 cover02p152 cover02p153 cover02p154 cover02d155

private theorem cover02p164 : Certified face02.2 face02.1 (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem cover02p166 : Certified face02.2 face02.1 (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem cover02p168 : Certified face02.2 face02.1 (-7) (-3) 2048 :=
  ⟨(.split (.box (-15) (-7) 4096) (.split (.box (-31) (-11) 8192) (.split (.box (-63) (-19) 16384) (.box (-63) (-17) 16384) (.box (-61) (-19) 16384) (.box (-61) (-17) 16384)) (.box (-29) (-11) 8192) (.box (-29) (-9) 8192)) (.box (-13) (-7) 4096) (.box (-13) (-5) 4096)),by decide +kernel⟩

private theorem cover02p169 : Certified face02.2 face02.1 (-7) (-1) 2048 :=
  ⟨(.split (.split (.split (.box (-63) (-15) 16384) (.box (-63) (-13) 16384) (.box (-61) (-15) 16384) (.box (-61) (-13) 16384)) (.box (-31) (-5) 8192) (.box (-29) (-7) 8192) (.box (-29) (-5) 8192)) (.split (.box (-31) (-3) 8192) (.box (-31) (-1) 8192) (.box (-29) (-3) 8192) (.box (-29) (-1) 8192)) (.split (.box (-27) (-7) 8192) (.box (-27) (-5) 8192) (.box (-25) (-7) 8192) (.box (-25) (-5) 8192)) (.split (.box (-27) (-3) 8192) (.box (-27) (-1) 8192) (.box (-25) (-3) 8192) (.box (-25) (-1) 8192))),by decide +kernel⟩

private theorem cover02p170 : Certified face02.2 face02.1 (-5) (-3) 2048 :=
  ⟨(.split (.box (-11) (-7) 4096) (.box (-11) (-5) 4096) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)),by decide +kernel⟩

private theorem cover02p171 : Certified face02.2 face02.1 (-5) (-1) 2048 :=
  ⟨(.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.box (-9) (-3) 4096) (.box (-9) (-1) 4096)),by decide +kernel⟩

private theorem cover02d167 : Certified face02.2 face02.1 (-3) (-1) 1024 :=
  merge (-3) (-1) 1024 cover02p168 cover02p169 cover02p170 cover02p171

private theorem cover02p172 : Certified face02.2 face02.1 (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.box (-3) (-5) 2048) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem cover02p173 : Certified face02.2 face02.1 (-1) (-1) 1024 :=
  ⟨(.split (.box (-3) (-3) 2048) (.split (.box (-7) (-3) 4096) (.box (-7) (-1) 4096) (.box (-5) (-3) 4096) (.box (-5) (-1) 4096)) (.box (-1) (-3) 2048) (.box (-1) (-1) 2048)),by decide +kernel⟩

private theorem cover02d165 : Certified face02.2 face02.1 (-1) (-1) 512 :=
  merge (-1) (-1) 512 cover02p166 cover02d167 cover02p172 cover02p173

private theorem cover02d149 : Certified face02.2 face02.1 (-1) (-1) 256 :=
  merge (-1) (-1) 256 cover02p150 cover02d151 cover02p164 cover02d165

private theorem cover02d141 : Certified face02.2 face02.1 (-1) (-1) 128 :=
  merge (-1) (-1) 128 cover02p142 cover02d143 cover02p148 cover02d149

private theorem cover02d129 : Certified face02.2 face02.1 (-1) (-1) 64 :=
  merge (-1) (-1) 64 cover02p130 cover02d131 cover02p140 cover02d141

private theorem cover02d37 : Certified face02.2 face02.1 (-1) (-1) 32 :=
  merge (-1) (-1) 32 cover02p38 cover02d39 cover02p128 cover02d129

private theorem cover02d21 : Certified face02.2 face02.1 (-1) (-1) 16 :=
  merge (-1) (-1) 16 cover02p22 cover02d23 cover02p36 cover02d37

private theorem cover02d9 : Certified face02.2 face02.1 (-1) (-1) 8 :=
  merge (-1) (-1) 8 cover02p10 cover02d11 cover02p20 cover02d21

private theorem cover02d5 : Certified face02.2 face02.1 (-1) (-1) 4 :=
  merge (-1) (-1) 4 cover02p6 cover02p7 cover02p8 cover02d9

private theorem cover02d1 : Certified face02.2 face02.1 (-1) (-1) 2 :=
  merge (-1) (-1) 2 cover02p2 cover02p3 cover02p4 cover02d5

private theorem cover02p175 : Certified face02.2 face02.1 (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem cover02p176 : Certified face02.2 face02.1 (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem cover02p178 : Certified face02.2 face02.1 (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.box (-9) 1 32) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem cover02p179 : Certified face02.2 face02.1 (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem cover02p181 : Certified face02.2 face02.1 (-3) 1 16 :=
  ⟨(.split (.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)) (.box (-7) 3 32) (.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.box (-9) 3 64)) (.box (-5) 3 32)),by decide +kernel⟩

private theorem cover02p182 : Certified face02.2 face02.1 (-3) 3 16 :=
  ⟨(.box (-3) 3 16),by decide +kernel⟩

private theorem cover02p184 : Certified face02.2 face02.1 (-3) 1 32 :=
  ⟨(.split (.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)) (.box (-7) 3 64) (.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))) (.box (-5) 3 64)),by decide +kernel⟩

private theorem cover02p185 : Certified face02.2 face02.1 (-3) 3 32 :=
  ⟨(.box (-3) 3 32),by decide +kernel⟩

private theorem cover02p187 : Certified face02.2 face02.1 (-3) 1 64 :=
  ⟨(.split (.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)) (.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.split (.box (-27) 13 512) (.box (-27) 15 512) (.box (-25) 13 512) (.box (-25) 15 512))) (.split (.box (-11) 1 256) (.box (-11) 3 256) (.box (-9) 1 256) (.box (-9) 3 256)) (.split (.box (-11) 5 256) (.split (.box (-23) 13 512) (.box (-23) 15 512) (.box (-21) 13 512) (.box (-21) 15 512)) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.split (.box (-19) 13 512) (.box (-19) 15 512) (.box (-17) 13 512) (.box (-17) 15 512)))),by decide +kernel⟩

private theorem cover02p188 : Certified face02.2 face02.1 (-3) 3 64 :=
  ⟨(.split (.box (-7) 5 128) (.box (-7) 7 128) (.box (-5) 5 128) (.box (-5) 7 128)),by decide +kernel⟩

private theorem cover02p190 : Certified face02.2 face02.1 (-3) 1 128 :=
  ⟨(.split (.split (.box (-15) 1 512) (.box (-15) 3 512) (.box (-13) 1 512) (.box (-13) 3 512)) (.box (-7) 3 256) (.split (.box (-11) 1 512) (.box (-11) 3 512) (.box (-9) 1 512) (.box (-9) 3 512)) (.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512))),by decide +kernel⟩

private theorem cover02p191 : Certified face02.2 face02.1 (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512))),by decide +kernel⟩

private theorem cover02p193 : Certified face02.2 face02.1 (-3) 1 256 :=
  ⟨(.split (.split (.box (-15) 1 1024) (.box (-15) 3 1024) (.box (-13) 1 1024) (.box (-13) 3 1024)) (.box (-7) 3 512) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024))),by decide +kernel⟩

private theorem cover02p194 : Certified face02.2 face02.1 (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.split (.box (-11) 9 1024) (.box (-11) 11 1024) (.box (-9) 9 1024) (.box (-9) 11 1024)) (.split (.box (-11) 13 1024) (.box (-11) 15 1024) (.box (-9) 13 1024) (.box (-9) 15 1024))),by decide +kernel⟩

private theorem cover02p196 : Certified face02.2 face02.1 (-3) 1 512 :=
  ⟨(.split (.split (.box (-15) 1 2048) (.box (-15) 3 2048) (.box (-13) 1 2048) (.box (-13) 3 2048)) (.split (.box (-15) 5 2048) (.box (-15) 7 2048) (.box (-13) 5 2048) (.box (-13) 7 2048)) (.split (.box (-11) 1 2048) (.box (-11) 3 2048) (.split (.box (-19) 1 4096) (.box (-19) 3 4096) (.box (-17) 1 4096) (.box (-17) 3 4096)) (.split (.box (-19) 5 4096) (.box (-19) 7 4096) (.box (-17) 5 4096) (.box (-17) 7 4096))) (.split (.box (-11) 5 2048) (.box (-11) 7 2048) (.split (.box (-19) 9 4096) (.box (-19) 11 4096) (.box (-17) 9 4096) (.box (-17) 11 4096)) (.split (.box (-19) 13 4096) (.box (-19) 15 4096) (.box (-17) 13 4096) (.box (-17) 15 4096)))),by decide +kernel⟩

private theorem cover02p197 : Certified face02.2 face02.1 (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.split (.box (-11) 9 2048) (.box (-11) 11 2048) (.split (.box (-19) 17 4096) (.box (-19) 19 4096) (.box (-17) 17 4096) (.box (-17) 19 4096)) (.split (.box (-19) 21 4096) (.box (-19) 23 4096) (.box (-17) 21 4096) (.box (-17) 23 4096))) (.split (.box (-11) 13 2048) (.box (-11) 15 2048) (.box (-9) 13 2048) (.box (-9) 15 2048))),by decide +kernel⟩

private theorem cover02p200 : Certified face02.2 face02.1 (-7) 1 2048 :=
  ⟨(.split (.split (.box (-31) 1 8192) (.box (-31) 3 8192) (.box (-29) 1 8192) (.box (-29) 3 8192)) (.split (.box (-31) 5 8192) (.box (-31) 7 8192) (.box (-29) 5 8192) (.box (-29) 7 8192)) (.split (.box (-27) 1 8192) (.box (-27) 3 8192) (.box (-25) 1 8192) (.box (-25) 3 8192)) (.split (.box (-27) 5 8192) (.box (-27) 7 8192) (.box (-25) 5 8192) (.box (-25) 7 8192))),by decide +kernel⟩

private theorem cover02p202 : Certified face02.2 face02.1 (-15) 5 4096 :=
  ⟨(.split (.box (-31) 9 8192) (.box (-31) 11 8192) (.box (-29) 9 8192) (.split (.box (-59) 21 16384) (.box (-59) 23 16384) (.box (-57) 21 16384) (.box (-57) 23 16384))),by decide +kernel⟩

private theorem cover02p203 : Certified face02.2 face02.1 (-15) 7 4096 :=
  ⟨(.split (.box (-31) 13 8192) (.box (-31) 15 8192) (.split (.box (-59) 25 16384) (.box (-59) 27 16384) (.box (-57) 25 16384) (.box (-57) 27 16384)) (.box (-29) 15 8192)),by decide +kernel⟩

private theorem cover02p204 : Certified face02.2 face02.1 (-13) 5 4096 :=
  ⟨(.split (.box (-27) 9 8192) (.split (.box (-55) 21 16384) (.box (-55) 23 16384) (.box (-53) 21 16384) (.box (-53) 23 16384)) (.box (-25) 9 8192) (.split (.box (-51) 21 16384) (.box (-51) 23 16384) (.box (-49) 21 16384) (.box (-49) 23 16384))),by decide +kernel⟩

private theorem cover02p205 : Certified face02.2 face02.1 (-13) 7 4096 :=
  ⟨(.split (.split (.box (-55) 25 16384) (.box (-55) 27 16384) (.box (-53) 25 16384) (.box (-53) 27 16384)) (.split (.box (-55) 29 16384) (.split (.box (-111) 61 32768) (.box (-111) 63 32768) (.box (-109) 61 32768) (.box (-109) 63 32768)) (.box (-53) 29 16384) (.split (.box (-107) 61 32768) (.box (-107) 63 32768) (.box (-105) 61 32768) (.box (-105) 63 32768))) (.split (.box (-51) 25 16384) (.box (-51) 27 16384) (.box (-49) 25 16384) (.box (-49) 27 16384)) (.split (.box (-51) 29 16384) (.box (-51) 31 16384) (.box (-49) 29 16384) (.box (-49) 31 16384))),by decide +kernel⟩

private theorem cover02d201 : Certified face02.2 face02.1 (-7) 3 2048 :=
  merge (-7) 3 2048 cover02p202 cover02p203 cover02p204 cover02p205

private theorem cover02p206 : Certified face02.2 face02.1 (-5) 1 2048 :=
  ⟨(.split (.box (-11) 1 4096) (.split (.box (-23) 5 8192) (.box (-23) 7 8192) (.box (-21) 5 8192) (.box (-21) 7 8192)) (.box (-9) 1 4096) (.box (-9) 3 4096)),by decide +kernel⟩

private theorem cover02p207 : Certified face02.2 face02.1 (-5) 3 2048 :=
  ⟨(.split (.split (.box (-23) 9 8192) (.box (-23) 11 8192) (.box (-21) 9 8192) (.box (-21) 11 8192)) (.split (.box (-23) 13 8192) (.box (-23) 15 8192) (.box (-21) 13 8192) (.box (-21) 15 8192)) (.box (-9) 5 4096) (.box (-9) 7 4096)),by decide +kernel⟩

private theorem cover02d199 : Certified face02.2 face02.1 (-3) 1 1024 :=
  merge (-3) 1 1024 cover02p200 cover02d201 cover02p206 cover02p207

private theorem cover02p210 : Certified face02.2 face02.1 (-15) 9 4096 :=
  ⟨(.split (.box (-31) 17 8192) (.box (-31) 19 8192) (.box (-29) 17 8192) (.box (-29) 19 8192)),by decide +kernel⟩

private theorem cover02p211 : Certified face02.2 face02.1 (-15) 11 4096 :=
  ⟨(.split (.box (-31) 21 8192) (.box (-31) 23 8192) (.box (-29) 21 8192) (.box (-29) 23 8192)),by decide +kernel⟩

private theorem cover02p213 : Certified face02.2 face02.1 (-27) 17 8192 :=
  ⟨(.split (.split (.box (-111) 65 32768) (.box (-111) 67 32768) (.box (-109) 65 32768) (.box (-109) 67 32768)) (.split (.box (-111) 69 32768) (.box (-111) 71 32768) (.box (-109) 69 32768) (.box (-109) 71 32768)) (.split (.box (-107) 65 32768) (.split (.box (-215) 133 65536) (.box (-215) 135 65536) (.box (-213) 133 65536) (.box (-213) 135 65536)) (.box (-105) 65 32768) (.box (-105) 67 32768)) (.split (.split (.box (-215) 137 65536) (.box (-215) 139 65536) (.box (-213) 137 65536) (.box (-213) 139 65536)) (.split (.box (-215) 141 65536) (.box (-215) 143 65536) (.box (-213) 141 65536) (.box (-213) 143 65536)) (.split (.box (-211) 137 65536) (.box (-211) 139 65536) (.box (-209) 137 65536) (.box (-209) 139 65536)) (.split (.box (-211) 141 65536) (.box (-211) 143 65536) (.box (-209) 141 65536) (.box (-209) 143 65536)))),by decide +kernel⟩

private theorem cover02p215 : Certified face02.2 face02.1 (-55) 37 16384 :=
  ⟨(.split (.box (-111) 73 32768) (.box (-111) 75 32768) (.box (-109) 73 32768) (.box (-109) 75 32768)),by decide +kernel⟩

private theorem cover02p216 : Certified face02.2 face02.1 (-55) 39 16384 :=
  ⟨(.split (.box (-111) 77 32768) (.box (-111) 79 32768) (.box (-109) 77 32768) (.box (-109) 79 32768)),by decide +kernel⟩

private theorem cover02p217 : Certified face02.2 face02.1 (-53) 37 16384 :=
  ⟨(.split (.split (.box (-215) 145 65536) (.box (-215) 147 65536) (.box (-213) 145 65536) (.box (-213) 147 65536)) (.split (.box (-215) 149 65536) (.box (-215) 151 65536) (.box (-213) 149 65536) (.box (-213) 151 65536)) (.split (.box (-211) 145 65536) (.box (-211) 147 65536) (.box (-209) 145 65536) (.box (-209) 147 65536)) (.split (.box (-211) 149 65536) (.box (-211) 151 65536) (.box (-209) 149 65536) (.box (-209) 151 65536))),by decide +kernel⟩

private theorem cover02p218 : Certified face02.2 face02.1 (-53) 39 16384 :=
  ⟨(.split (.split (.box (-215) 153 65536) (.box (-215) 155 65536) (.box (-213) 153 65536) (.box (-213) 155 65536)) (.split (.box (-215) 157 65536) (.box (-215) 159 65536) (.box (-213) 157 65536) (.box (-213) 159 65536)) (.split (.box (-211) 153 65536) (.box (-211) 155 65536) (.box (-209) 153 65536) (.box (-209) 155 65536)) (.split (.box (-211) 157 65536) (.box (-211) 159 65536) (.box (-209) 157 65536) (.box (-209) 159 65536))),by decide +kernel⟩

private theorem cover02d214 : Certified face02.2 face02.1 (-27) 19 8192 :=
  merge (-27) 19 8192 cover02p215 cover02p216 cover02p217 cover02p218

private theorem cover02p219 : Certified face02.2 face02.1 (-25) 17 8192 :=
  ⟨(.split (.split (.box (-103) 65 32768) (.box (-103) 67 32768) (.box (-101) 65 32768) (.box (-101) 67 32768)) (.split (.box (-103) 69 32768) (.box (-103) 71 32768) (.box (-101) 69 32768) (.box (-101) 71 32768)) (.box (-49) 33 16384) (.box (-49) 35 16384)),by decide +kernel⟩

private theorem cover02p220 : Certified face02.2 face02.1 (-25) 19 8192 :=
  ⟨(.split (.split (.box (-103) 73 32768) (.box (-103) 75 32768) (.box (-101) 73 32768) (.box (-101) 75 32768)) (.split (.box (-103) 77 32768) (.box (-103) 79 32768) (.box (-101) 77 32768) (.box (-101) 79 32768)) (.box (-49) 37 16384) (.box (-49) 39 16384)),by decide +kernel⟩

private theorem cover02d212 : Certified face02.2 face02.1 (-13) 9 4096 :=
  merge (-13) 9 4096 cover02p213 cover02d214 cover02p219 cover02p220

private theorem cover02p222 : Certified face02.2 face02.1 (-27) 21 8192 :=
  ⟨(.split (.split (.box (-111) 81 32768) (.box (-111) 83 32768) (.box (-109) 81 32768) (.box (-109) 83 32768)) (.box (-55) 43 16384) (.split (.split (.box (-215) 161 65536) (.box (-215) 163 65536) (.box (-213) 161 65536) (.box (-213) 163 65536)) (.split (.box (-215) 165 65536) (.box (-215) 167 65536) (.box (-213) 165 65536) (.box (-213) 167 65536)) (.split (.box (-211) 161 65536) (.box (-211) 163 65536) (.box (-209) 161 65536) (.box (-209) 163 65536)) (.split (.box (-211) 165 65536) (.box (-211) 167 65536) (.box (-209) 165 65536) (.box (-209) 167 65536))) (.split (.box (-107) 85 32768) (.box (-107) 87 32768) (.split (.box (-211) 169 65536) (.box (-211) 171 65536) (.box (-209) 169 65536) (.box (-209) 171 65536)) (.box (-105) 87 32768))),by decide +kernel⟩

private theorem cover02p223 : Certified face02.2 face02.1 (-27) 23 8192 :=
  ⟨(.split (.box (-55) 45 16384) (.box (-55) 47 16384) (.split (.box (-107) 89 32768) (.box (-107) 91 32768) (.box (-105) 89 32768) (.box (-105) 91 32768)) (.box (-53) 47 16384)),by decide +kernel⟩

private theorem cover02p224 : Certified face02.2 face02.1 (-25) 21 8192 :=
  ⟨(.split (.split (.box (-103) 81 32768) (.box (-103) 83 32768) (.box (-101) 81 32768) (.box (-101) 83 32768)) (.split (.box (-103) 85 32768) (.box (-103) 87 32768) (.box (-101) 85 32768) (.box (-101) 87 32768)) (.box (-49) 41 16384) (.box (-49) 43 16384)),by decide +kernel⟩

private theorem cover02p225 : Certified face02.2 face02.1 (-25) 23 8192 :=
  ⟨(.split (.split (.box (-103) 89 32768) (.box (-103) 91 32768) (.box (-101) 89 32768) (.box (-101) 91 32768)) (.split (.box (-103) 93 32768) (.box (-103) 95 32768) (.box (-101) 93 32768) (.box (-101) 95 32768)) (.box (-49) 45 16384) (.box (-49) 47 16384)),by decide +kernel⟩

private theorem cover02d221 : Certified face02.2 face02.1 (-13) 11 4096 :=
  merge (-13) 11 4096 cover02p222 cover02p223 cover02p224 cover02p225

private theorem cover02d209 : Certified face02.2 face02.1 (-7) 5 2048 :=
  merge (-7) 5 2048 cover02p210 cover02p211 cover02d212 cover02d221

private theorem cover02p226 : Certified face02.2 face02.1 (-7) 7 2048 :=
  ⟨(.split (.split (.box (-31) 25 8192) (.box (-31) 27 8192) (.box (-29) 25 8192) (.box (-29) 27 8192)) (.split (.box (-31) 29 8192) (.box (-31) 31 8192) (.box (-29) 29 8192) (.box (-29) 31 8192)) (.split (.split (.box (-55) 49 16384) (.box (-55) 51 16384) (.box (-53) 49 16384) (.box (-53) 51 16384)) (.split (.box (-55) 53 16384) (.box (-55) 55 16384) (.box (-53) 53 16384) (.box (-53) 55 16384)) (.split (.box (-51) 49 16384) (.box (-51) 51 16384) (.box (-49) 49 16384) (.box (-49) 51 16384)) (.split (.box (-51) 53 16384) (.box (-51) 55 16384) (.box (-49) 53 16384) (.box (-49) 55 16384))) (.split (.box (-27) 29 8192) (.box (-27) 31 8192) (.split (.box (-51) 57 16384) (.box (-51) 59 16384) (.box (-49) 57 16384) (.box (-49) 59 16384)) (.box (-25) 31 8192))),by decide +kernel⟩

private theorem cover02p227 : Certified face02.2 face02.1 (-5) 5 2048 :=
  ⟨(.split (.split (.box (-23) 17 8192) (.box (-23) 19 8192) (.box (-21) 17 8192) (.box (-21) 19 8192)) (.split (.box (-23) 21 8192) (.box (-23) 23 8192) (.box (-21) 21 8192) (.box (-21) 23 8192)) (.box (-9) 9 4096) (.box (-9) 11 4096)),by decide +kernel⟩

private theorem cover02p228 : Certified face02.2 face02.1 (-5) 7 2048 :=
  ⟨(.split (.split (.box (-23) 25 8192) (.box (-23) 27 8192) (.box (-21) 25 8192) (.box (-21) 27 8192)) (.split (.box (-23) 29 8192) (.box (-23) 31 8192) (.box (-21) 29 8192) (.box (-21) 31 8192)) (.box (-9) 13 4096) (.box (-9) 15 4096)),by decide +kernel⟩

private theorem cover02d208 : Certified face02.2 face02.1 (-3) 3 1024 :=
  merge (-3) 3 1024 cover02d209 cover02p226 cover02p227 cover02p228

private theorem cover02p229 : Certified face02.2 face02.1 (-1) 1 1024 :=
  ⟨(.split (.split (.box (-7) 1 4096) (.box (-7) 3 4096) (.box (-5) 1 4096) (.box (-5) 3 4096)) (.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.box (-5) 5 4096) (.box (-5) 7 4096)) (.box (-1) 1 2048) (.split (.box (-3) 5 4096) (.box (-3) 7 4096) (.box (-1) 5 4096) (.box (-1) 7 4096))),by decide +kernel⟩

private theorem cover02p230 : Certified face02.2 face02.1 (-1) 3 1024 :=
  ⟨(.split (.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)) (.split (.box (-7) 13 4096) (.box (-7) 15 4096) (.box (-5) 13 4096) (.box (-5) 15 4096)) (.split (.box (-3) 9 4096) (.box (-3) 11 4096) (.box (-1) 9 4096) (.box (-1) 11 4096)) (.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.box (-1) 13 4096) (.box (-1) 15 4096))),by decide +kernel⟩

private theorem cover02d198 : Certified face02.2 face02.1 (-1) 1 512 :=
  merge (-1) 1 512 cover02d199 cover02d208 cover02p229 cover02p230

private theorem cover02p232 : Certified face02.2 face02.1 (-3) 5 1024 :=
  ⟨(.split (.split (.split (.box (-31) 33 8192) (.box (-31) 35 8192) (.box (-29) 33 8192) (.box (-29) 35 8192)) (.box (-15) 19 4096) (.split (.box (-27) 33 8192) (.box (-27) 35 8192) (.box (-25) 33 8192) (.box (-25) 35 8192)) (.split (.box (-27) 37 8192) (.box (-27) 39 8192) (.box (-25) 37 8192) (.box (-25) 39 8192))) (.split (.box (-15) 21 4096) (.box (-15) 23 4096) (.box (-13) 21 4096) (.box (-13) 23 4096)) (.split (.split (.box (-23) 33 8192) (.box (-23) 35 8192) (.box (-21) 33 8192) (.box (-21) 35 8192)) (.box (-11) 19 4096) (.box (-9) 17 4096) (.box (-9) 19 4096)) (.split (.box (-11) 21 4096) (.box (-11) 23 4096) (.box (-9) 21 4096) (.box (-9) 23 4096))),by decide +kernel⟩

private theorem cover02p233 : Certified face02.2 face02.1 (-3) 7 1024 :=
  ⟨(.split (.box (-7) 13 2048) (.box (-7) 15 2048) (.split (.box (-11) 25 4096) (.box (-11) 27 4096) (.box (-9) 25 4096) (.box (-9) 27 4096)) (.box (-5) 15 2048)),by decide +kernel⟩

private theorem cover02p234 : Certified face02.2 face02.1 (-1) 5 1024 :=
  ⟨(.split (.split (.box (-7) 17 4096) (.box (-7) 19 4096) (.box (-5) 17 4096) (.box (-5) 19 4096)) (.box (-3) 11 2048) (.box (-1) 9 2048) (.box (-1) 11 2048)),by decide +kernel⟩

private theorem cover02p235 : Certified face02.2 face02.1 (-1) 7 1024 :=
  ⟨(.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048)),by decide +kernel⟩

private theorem cover02d231 : Certified face02.2 face02.1 (-1) 3 512 :=
  merge (-1) 3 512 cover02p232 cover02p233 cover02p234 cover02p235

private theorem cover02d195 : Certified face02.2 face02.1 (-1) 1 256 :=
  merge (-1) 1 256 cover02p196 cover02p197 cover02d198 cover02d231

private theorem cover02p237 : Certified face02.2 face02.1 (-3) 5 512 :=
  ⟨(.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.split (.box (-11) 17 2048) (.box (-11) 19 2048) (.box (-9) 17 2048) (.box (-9) 19 2048)) (.split (.box (-11) 21 2048) (.box (-11) 23 2048) (.box (-9) 21 2048) (.box (-9) 23 2048))),by decide +kernel⟩

private theorem cover02p238 : Certified face02.2 face02.1 (-3) 7 512 :=
  ⟨(.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)),by decide +kernel⟩

private theorem cover02p239 : Certified face02.2 face02.1 (-1) 5 512 :=
  ⟨(.split (.split (.box (-7) 17 2048) (.box (-7) 19 2048) (.box (-5) 17 2048) (.box (-5) 19 2048)) (.split (.box (-7) 21 2048) (.box (-7) 23 2048) (.box (-5) 21 2048) (.box (-5) 23 2048)) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.split (.box (-3) 21 2048) (.box (-3) 23 2048) (.box (-1) 21 2048) (.box (-1) 23 2048))),by decide +kernel⟩

private theorem cover02p240 : Certified face02.2 face02.1 (-1) 7 512 :=
  ⟨(.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.split (.box (-3) 25 2048) (.box (-3) 27 2048) (.box (-1) 25 2048) (.box (-1) 27 2048)) (.split (.box (-3) 29 2048) (.box (-3) 31 2048) (.box (-1) 29 2048) (.box (-1) 31 2048))),by decide +kernel⟩

private theorem cover02d236 : Certified face02.2 face02.1 (-1) 3 256 :=
  merge (-1) 3 256 cover02p237 cover02p238 cover02p239 cover02p240

private theorem cover02d192 : Certified face02.2 face02.1 (-1) 1 128 :=
  merge (-1) 1 128 cover02p193 cover02p194 cover02d195 cover02d236

private theorem cover02p242 : Certified face02.2 face02.1 (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem cover02p243 : Certified face02.2 face02.1 (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem cover02p244 : Certified face02.2 face02.1 (-1) 5 256 :=
  ⟨(.split (.split (.box (-7) 17 1024) (.box (-7) 19 1024) (.box (-5) 17 1024) (.box (-5) 19 1024)) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.split (.box (-3) 33 2048) (.box (-3) 35 2048) (.box (-1) 33 2048) (.box (-1) 35 2048)) (.split (.box (-3) 37 2048) (.box (-3) 39 2048) (.box (-1) 37 2048) (.box (-1) 39 2048))) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.split (.box (-3) 41 2048) (.box (-3) 43 2048) (.box (-1) 41 2048) (.box (-1) 43 2048)) (.split (.box (-3) 45 2048) (.box (-3) 47 2048) (.box (-1) 45 2048) (.box (-1) 47 2048)))),by decide +kernel⟩

private theorem cover02p245 : Certified face02.2 face02.1 (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.split (.box (-3) 49 2048) (.box (-3) 51 2048) (.box (-1) 49 2048) (.box (-1) 51 2048)) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem cover02d241 : Certified face02.2 face02.1 (-1) 3 128 :=
  merge (-1) 3 128 cover02p242 cover02p243 cover02p244 cover02p245

private theorem cover02d189 : Certified face02.2 face02.1 (-1) 1 64 :=
  merge (-1) 1 64 cover02p190 cover02p191 cover02d192 cover02d241

private theorem cover02p246 : Certified face02.2 face02.1 (-1) 3 64 :=
  ⟨(.split (.box (-3) 5 128) (.box (-3) 7 128) (.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.box (-1) 17 512) (.box (-1) 19 512)) (.box (-1) 11 256)) (.box (-1) 7 128)),by decide +kernel⟩

private theorem cover02d186 : Certified face02.2 face02.1 (-1) 1 32 :=
  merge (-1) 1 32 cover02p187 cover02p188 cover02d189 cover02p246

private theorem cover02p247 : Certified face02.2 face02.1 (-1) 3 32 :=
  ⟨(.box (-1) 3 32),by decide +kernel⟩

private theorem cover02d183 : Certified face02.2 face02.1 (-1) 1 16 :=
  merge (-1) 1 16 cover02p184 cover02p185 cover02d186 cover02p247

private theorem cover02p248 : Certified face02.2 face02.1 (-1) 3 16 :=
  ⟨(.box (-1) 3 16),by decide +kernel⟩

private theorem cover02d180 : Certified face02.2 face02.1 (-1) 1 8 :=
  merge (-1) 1 8 cover02p181 cover02p182 cover02d183 cover02p248

private theorem cover02p249 : Certified face02.2 face02.1 (-1) 3 8 :=
  ⟨(.box (-1) 3 8),by decide +kernel⟩

private theorem cover02d177 : Certified face02.2 face02.1 (-1) 1 4 :=
  merge (-1) 1 4 cover02p178 cover02p179 cover02d180 cover02p249

private theorem cover02p250 : Certified face02.2 face02.1 (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem cover02d174 : Certified face02.2 face02.1 (-1) 1 2 :=
  merge (-1) 1 2 cover02p175 cover02p176 cover02d177 cover02p250

private theorem cover02p252 : Certified face02.2 face02.1 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem cover02p254 : Certified face02.2 face02.1 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem cover02p256 : Certified face02.2 face02.1 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem cover02p258 : Certified face02.2 face02.1 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem cover02p259 : Certified face02.2 face02.1 1 (-1) 32 :=
  ⟨(.split (.box 1 (-3) 64) (.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)) (.box 3 (-3) 64) (.box 3 (-1) 64)),by decide +kernel⟩

private theorem cover02p260 : Certified face02.2 face02.1 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem cover02p261 : Certified face02.2 face02.1 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem cover02d257 : Certified face02.2 face02.1 1 (-1) 16 :=
  merge 1 (-1) 16 cover02p258 cover02p259 cover02p260 cover02p261

private theorem cover02p262 : Certified face02.2 face02.1 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem cover02p263 : Certified face02.2 face02.1 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem cover02d255 : Certified face02.2 face02.1 1 (-1) 8 :=
  merge 1 (-1) 8 cover02p256 cover02d257 cover02p262 cover02p263

private theorem cover02p264 : Certified face02.2 face02.1 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem cover02p265 : Certified face02.2 face02.1 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem cover02d253 : Certified face02.2 face02.1 1 (-1) 4 :=
  merge 1 (-1) 4 cover02p254 cover02d255 cover02p264 cover02p265

private theorem cover02p266 : Certified face02.2 face02.1 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem cover02p267 : Certified face02.2 face02.1 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem cover02d251 : Certified face02.2 face02.1 1 (-1) 2 :=
  merge 1 (-1) 2 cover02p252 cover02d253 cover02p266 cover02p267

private theorem cover02p276 : Certified face02.2 face02.1 1 1 512 :=
  ⟨(.split (.split (.box 1 1 2048) (.box 1 3 2048) (.box 3 1 2048) (.box 3 3 2048)) (.split (.box 1 5 2048) (.box 1 7 2048) (.box 3 5 2048) (.box 3 7 2048)) (.split (.box 5 1 2048) (.box 5 3 2048) (.box 7 1 2048) (.box 7 3 2048)) (.split (.box 5 5 2048) (.box 5 7 2048) (.box 7 5 2048) (.box 7 7 2048))),by decide +kernel⟩

private theorem cover02p277 : Certified face02.2 face02.1 1 3 512 :=
  ⟨(.split (.split (.box 1 9 2048) (.box 1 11 2048) (.box 3 9 2048) (.box 3 11 2048)) (.split (.box 1 13 2048) (.box 1 15 2048) (.box 3 13 2048) (.box 3 15 2048)) (.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)) (.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048))),by decide +kernel⟩

private theorem cover02p278 : Certified face02.2 face02.1 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.box 5 3 1024) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem cover02p279 : Certified face02.2 face02.1 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem cover02d275 : Certified face02.2 face02.1 1 1 256 :=
  merge 1 1 256 cover02p276 cover02p277 cover02p278 cover02p279

private theorem cover02p281 : Certified face02.2 face02.1 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)) (.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem cover02p282 : Certified face02.2 face02.1 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem cover02p283 : Certified face02.2 face02.1 3 5 512 :=
  ⟨(.split (.split (.box 9 17 2048) (.box 9 19 2048) (.box 11 17 2048) (.box 11 19 2048)) (.split (.box 9 21 2048) (.box 9 23 2048) (.box 11 21 2048) (.box 11 23 2048)) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem cover02p284 : Certified face02.2 face02.1 3 7 512 :=
  ⟨(.split (.split (.box 9 25 2048) (.box 9 27 2048) (.box 11 25 2048) (.box 11 27 2048)) (.split (.box 9 29 2048) (.box 9 31 2048) (.box 11 29 2048) (.box 11 31 2048)) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem cover02d280 : Certified face02.2 face02.1 1 3 256 :=
  merge 1 3 256 cover02p281 cover02p282 cover02p283 cover02p284

private theorem cover02p285 : Certified face02.2 face02.1 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem cover02p286 : Certified face02.2 face02.1 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem cover02d274 : Certified face02.2 face02.1 1 1 128 :=
  merge 1 1 128 cover02d275 cover02d280 cover02p285 cover02p286

private theorem cover02p289 : Certified face02.2 face02.1 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem cover02p290 : Certified face02.2 face02.1 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem cover02p291 : Certified face02.2 face02.1 3 9 512 :=
  ⟨(.split (.split (.box 9 33 2048) (.box 9 35 2048) (.box 11 33 2048) (.box 11 35 2048)) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem cover02p292 : Certified face02.2 face02.1 3 11 512 :=
  ⟨(.split (.box 5 21 1024) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem cover02d288 : Certified face02.2 face02.1 1 5 256 :=
  merge 1 5 256 cover02p289 cover02p290 cover02p291 cover02p292

private theorem cover02p294 : Certified face02.2 face02.1 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem cover02p295 : Certified face02.2 face02.1 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.box 3 31 1024)),by decide +kernel⟩

private theorem cover02p296 : Certified face02.2 face02.1 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem cover02p297 : Certified face02.2 face02.1 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem cover02d293 : Certified face02.2 face02.1 1 7 256 :=
  merge 1 7 256 cover02p294 cover02p295 cover02p296 cover02p297

private theorem cover02p298 : Certified face02.2 face02.1 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem cover02p299 : Certified face02.2 face02.1 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem cover02d287 : Certified face02.2 face02.1 1 3 128 :=
  merge 1 3 128 cover02d288 cover02d293 cover02p298 cover02p299

private theorem cover02p300 : Certified face02.2 face02.1 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem cover02p301 : Certified face02.2 face02.1 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem cover02d273 : Certified face02.2 face02.1 1 1 64 :=
  merge 1 1 64 cover02d274 cover02d287 cover02p300 cover02p301

private theorem cover02p302 : Certified face02.2 face02.1 1 3 64 :=
  ⟨(.split (.split (.split (.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)) (.box 1 19 512) (.split (.box 5 33 1024) (.box 5 35 1024) (.box 7 33 1024) (.box 7 35 1024)) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.box 1 7 128) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem cover02p303 : Certified face02.2 face02.1 3 1 64 :=
  ⟨(.box 3 1 64),by decide +kernel⟩

private theorem cover02p304 : Certified face02.2 face02.1 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem cover02d272 : Certified face02.2 face02.1 1 1 32 :=
  merge 1 1 32 cover02d273 cover02p302 cover02p303 cover02p304

private theorem cover02p305 : Certified face02.2 face02.1 1 3 32 :=
  ⟨(.box 1 3 32),by decide +kernel⟩

private theorem cover02p306 : Certified face02.2 face02.1 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem cover02p307 : Certified face02.2 face02.1 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem cover02d271 : Certified face02.2 face02.1 1 1 16 :=
  merge 1 1 16 cover02d272 cover02p305 cover02p306 cover02p307

private theorem cover02p308 : Certified face02.2 face02.1 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem cover02p309 : Certified face02.2 face02.1 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem cover02p310 : Certified face02.2 face02.1 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem cover02d270 : Certified face02.2 face02.1 1 1 8 :=
  merge 1 1 8 cover02d271 cover02p308 cover02p309 cover02p310

private theorem cover02p311 : Certified face02.2 face02.1 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem cover02p312 : Certified face02.2 face02.1 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem cover02p313 : Certified face02.2 face02.1 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem cover02d269 : Certified face02.2 face02.1 1 1 4 :=
  merge 1 1 4 cover02d270 cover02p311 cover02p312 cover02p313

private theorem cover02p314 : Certified face02.2 face02.1 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem cover02p315 : Certified face02.2 face02.1 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem cover02p316 : Certified face02.2 face02.1 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem cover02d268 : Certified face02.2 face02.1 1 1 2 :=
  merge 1 1 2 cover02d269 cover02p314 cover02p315 cover02p316

private theorem cover02d0 : Certified face02.2 face02.1 0 0 1 :=
  merge 0 0 1 cover02d1 cover02d174 cover02d251 cover02d268

theorem cover02 : Certified face02.2 face02.1 0 0 1 := cover02d0

end Page.Affine.Box
