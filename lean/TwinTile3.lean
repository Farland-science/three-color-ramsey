module

public import TwinCheck

@[expose] public section

open Page.Box
namespace Page.Twin

private theorem part3n2 : Verified (leaf row3 359600 550000 960700) (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem part3n3 : Verified (leaf row3 359600 550000 960700) (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem part3n4 : Verified (leaf row3 359600 550000 960700) (-1) (-3) 4 :=
  ⟨(.box (-1) (-3) 4),by decide +kernel⟩

private theorem part3n6 : Verified (leaf row3 359600 550000 960700) (-3) (-3) 8 :=
  ⟨(.box (-3) (-3) 8),by decide +kernel⟩

private theorem part3n7 : Verified (leaf row3 359600 550000 960700) (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.box (-5) (-3) 16) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.split (.box (-19) (-7) 64) (.box (-19) (-5) 64) (.box (-17) (-7) 64) (.box (-17) (-5) 64)) (.split (.box (-19) (-3) 64) (.box (-19) (-1) 64) (.box (-17) (-3) 64) (.box (-17) (-1) 64)))),by decide +kernel⟩

private theorem part3n8 : Verified (leaf row3 359600 550000 960700) (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.box (-3) (-5) 16) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem part3n11 : Verified (leaf row3 359600 550000 960700) (-7) (-7) 32 :=
  ⟨(.box (-7) (-7) 32),by decide +kernel⟩

private theorem part3n12 : Verified (leaf row3 359600 550000 960700) (-7) (-5) 32 :=
  ⟨(.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)),by decide +kernel⟩

private theorem part3n13 : Verified (leaf row3 359600 550000 960700) (-5) (-7) 32 :=
  ⟨(.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)),by decide +kernel⟩

private theorem part3n14 : Verified (leaf row3 359600 550000 960700) (-5) (-5) 32 :=
  ⟨(.split (.box (-11) (-11) 64) (.split (.box (-23) (-19) 128) (.box (-23) (-17) 128) (.box (-21) (-19) 128) (.box (-21) (-17) 128)) (.split (.box (-19) (-23) 128) (.box (-19) (-21) 128) (.box (-17) (-23) 128) (.box (-17) (-21) 128)) (.split (.box (-19) (-19) 128) (.box (-19) (-17) 128) (.box (-17) (-19) 128) (.box (-17) (-17) 128))),by decide +kernel⟩

private theorem part3n10 : Verified (leaf row3 359600 550000 960700) (-3) (-3) 16 :=
  branch (-3) (-3) 16 part3n11 part3n12 part3n13 part3n14

private theorem part3n16 : Verified (leaf row3 359600 550000 960700) (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.box (-15) (-5) 64) (.box (-13) (-7) 64) (.box (-13) (-5) 64)),by decide +kernel⟩

private theorem part3n17 : Verified (leaf row3 359600 550000 960700) (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.box (-13) (-3) 64) (.box (-13) (-1) 64)),by decide +kernel⟩

private theorem part3n19 : Verified (leaf row3 359600 550000 960700) (-11) (-7) 64 :=
  ⟨(.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)),by decide +kernel⟩

private theorem part3n20 : Verified (leaf row3 359600 550000 960700) (-11) (-5) 64 :=
  ⟨(.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)),by decide +kernel⟩

private theorem part3n21 : Verified (leaf row3 359600 550000 960700) (-9) (-7) 64 :=
  ⟨(.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)),by decide +kernel⟩

private theorem part3n22 : Verified (leaf row3 359600 550000 960700) (-9) (-5) 64 :=
  ⟨(.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128)),by decide +kernel⟩

private theorem part3n18 : Verified (leaf row3 359600 550000 960700) (-5) (-3) 32 :=
  branch (-5) (-3) 32 part3n19 part3n20 part3n21 part3n22

private theorem part3n23 : Verified (leaf row3 359600 550000 960700) (-5) (-1) 32 :=
  ⟨(.split (.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)) (.box (-11) (-1) 64) (.split (.box (-19) (-7) 128) (.box (-19) (-5) 128) (.box (-17) (-7) 128) (.box (-17) (-5) 128)) (.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.box (-17) (-3) 128) (.box (-17) (-1) 128))),by decide +kernel⟩

private theorem part3n15 : Verified (leaf row3 359600 550000 960700) (-3) (-1) 16 :=
  branch (-3) (-1) 16 part3n16 part3n17 part3n18 part3n23

private theorem part3n24 : Verified (leaf row3 359600 550000 960700) (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem part3n27 : Verified (leaf row3 359600 550000 960700) (-7) (-7) 64 :=
  ⟨(.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)),by decide +kernel⟩

private theorem part3n28 : Verified (leaf row3 359600 550000 960700) (-7) (-5) 64 :=
  ⟨(.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.split (.box (-27) (-23) 256) (.box (-27) (-21) 256) (.box (-25) (-23) 256) (.box (-25) (-21) 256)) (.split (.box (-27) (-19) 256) (.box (-27) (-17) 256) (.box (-25) (-19) 256) (.box (-25) (-17) 256))),by decide +kernel⟩

private theorem part3n29 : Verified (leaf row3 359600 550000 960700) (-5) (-7) 64 :=
  ⟨(.split (.box (-11) (-15) 128) (.split (.box (-23) (-27) 256) (.box (-23) (-25) 256) (.box (-21) (-27) 256) (.box (-21) (-25) 256)) (.box (-9) (-15) 128) (.box (-9) (-13) 128)),by decide +kernel⟩

private theorem part3n31 : Verified (leaf row3 359600 550000 960700) (-11) (-11) 128 :=
  ⟨(.split (.box (-23) (-23) 256) (.box (-23) (-21) 256) (.box (-21) (-23) 256) (.box (-21) (-21) 256)),by decide +kernel⟩

private theorem part3n32 : Verified (leaf row3 359600 550000 960700) (-11) (-9) 128 :=
  ⟨(.split (.box (-23) (-19) 256) (.box (-23) (-17) 256) (.box (-21) (-19) 256) (.box (-21) (-17) 256)),by decide +kernel⟩

private theorem part3n33 : Verified (leaf row3 359600 550000 960700) (-9) (-11) 128 :=
  ⟨(.split (.box (-19) (-23) 256) (.box (-19) (-21) 256) (.box (-17) (-23) 256) (.box (-17) (-21) 256)),by decide +kernel⟩

private theorem part3n34 : Verified (leaf row3 359600 550000 960700) (-9) (-9) 128 :=
  ⟨(.split (.box (-19) (-19) 256) (.split (.box (-39) (-35) 512) (.box (-39) (-33) 512) (.box (-37) (-35) 512) (.box (-37) (-33) 512)) (.split (.box (-35) (-39) 512) (.box (-35) (-37) 512) (.box (-33) (-39) 512) (.box (-33) (-37) 512)) (.split (.box (-35) (-35) 512) (.box (-35) (-33) 512) (.box (-33) (-35) 512) (.box (-33) (-33) 512))),by decide +kernel⟩

private theorem part3n30 : Verified (leaf row3 359600 550000 960700) (-5) (-5) 64 :=
  branch (-5) (-5) 64 part3n31 part3n32 part3n33 part3n34

private theorem part3n26 : Verified (leaf row3 359600 550000 960700) (-3) (-3) 32 :=
  branch (-3) (-3) 32 part3n27 part3n28 part3n29 part3n30

private theorem part3n36 : Verified (leaf row3 359600 550000 960700) (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.box (-15) (-5) 128) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem part3n37 : Verified (leaf row3 359600 550000 960700) (-7) (-1) 64 :=
  ⟨(.split (.box (-15) (-3) 128) (.box (-15) (-1) 128) (.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)) (.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.box (-25) (-3) 256) (.box (-25) (-1) 256))),by decide +kernel⟩

private theorem part3n39 : Verified (leaf row3 359600 550000 960700) (-11) (-7) 128 :=
  ⟨(.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.split (.box (-43) (-27) 512) (.box (-43) (-25) 512) (.box (-41) (-27) 512) (.box (-41) (-25) 512))),by decide +kernel⟩

private theorem part3n40 : Verified (leaf row3 359600 550000 960700) (-11) (-5) 128 :=
  ⟨(.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.split (.box (-43) (-23) 512) (.box (-43) (-21) 512) (.box (-41) (-23) 512) (.box (-41) (-21) 512)) (.box (-21) (-9) 256)),by decide +kernel⟩

private theorem part3n42 : Verified (leaf row3 359600 550000 960700) (-19) (-15) 256 :=
  ⟨(.split (.box (-39) (-31) 512) (.box (-39) (-29) 512) (.box (-37) (-31) 512) (.box (-37) (-29) 512)),by decide +kernel⟩

private theorem part3n43 : Verified (leaf row3 359600 550000 960700) (-19) (-13) 256 :=
  ⟨(.split (.box (-39) (-27) 512) (.box (-39) (-25) 512) (.box (-37) (-27) 512) (.box (-37) (-25) 512)),by decide +kernel⟩

private theorem part3n44 : Verified (leaf row3 359600 550000 960700) (-17) (-15) 256 :=
  ⟨(.split (.box (-35) (-31) 512) (.box (-35) (-29) 512) (.box (-33) (-31) 512) (.box (-33) (-29) 512)),by decide +kernel⟩

private theorem part3n45 : Verified (leaf row3 359600 550000 960700) (-17) (-13) 256 :=
  ⟨(.split (.box (-35) (-27) 512) (.box (-35) (-25) 512) (.box (-33) (-27) 512) (.box (-33) (-25) 512)),by decide +kernel⟩

private theorem part3n41 : Verified (leaf row3 359600 550000 960700) (-9) (-7) 128 :=
  branch (-9) (-7) 128 part3n42 part3n43 part3n44 part3n45

private theorem part3n47 : Verified (leaf row3 359600 550000 960700) (-19) (-11) 256 :=
  ⟨(.split (.box (-39) (-23) 512) (.box (-39) (-21) 512) (.box (-37) (-23) 512) (.split (.box (-75) (-43) 1024) (.box (-75) (-41) 1024) (.box (-73) (-43) 1024) (.box (-73) (-41) 1024))),by decide +kernel⟩

private theorem part3n48 : Verified (leaf row3 359600 550000 960700) (-19) (-9) 256 :=
  ⟨(.split (.box (-39) (-19) 512) (.box (-39) (-17) 512) (.split (.box (-75) (-39) 1024) (.box (-75) (-37) 1024) (.box (-73) (-39) 1024) (.box (-73) (-37) 1024)) (.split (.box (-75) (-35) 1024) (.box (-75) (-33) 1024) (.box (-73) (-35) 1024) (.box (-73) (-33) 1024))),by decide +kernel⟩

private theorem part3n49 : Verified (leaf row3 359600 550000 960700) (-17) (-11) 256 :=
  ⟨(.split (.split (.box (-71) (-47) 1024) (.box (-71) (-45) 1024) (.box (-69) (-47) 1024) (.box (-69) (-45) 1024)) (.split (.box (-71) (-43) 1024) (.box (-71) (-41) 1024) (.box (-69) (-43) 1024) (.box (-69) (-41) 1024)) (.box (-33) (-23) 512) (.split (.box (-67) (-43) 1024) (.box (-67) (-41) 1024) (.box (-65) (-43) 1024) (.box (-65) (-41) 1024))),by decide +kernel⟩

private theorem part3n52 : Verified (leaf row3 359600 550000 960700) (-71) (-39) 1024 :=
  ⟨(.split (.box (-143) (-79) 2048) (.box (-143) (-77) 2048) (.box (-141) (-79) 2048) (.box (-141) (-77) 2048)),by decide +kernel⟩

private theorem part3n53 : Verified (leaf row3 359600 550000 960700) (-71) (-37) 1024 :=
  ⟨(.split (.box (-143) (-75) 2048) (.box (-143) (-73) 2048) (.box (-141) (-75) 2048) (.box (-141) (-73) 2048)),by decide +kernel⟩

private theorem part3n54 : Verified (leaf row3 359600 550000 960700) (-69) (-39) 1024 :=
  ⟨(.split (.box (-139) (-79) 2048) (.box (-139) (-77) 2048) (.box (-137) (-79) 2048) (.box (-137) (-77) 2048)),by decide +kernel⟩

private theorem part3n56 : Verified (leaf row3 359600 550000 960700) (-139) (-75) 2048 :=
  ⟨(.split (.box (-279) (-151) 4096) (.box (-279) (-149) 4096) (.box (-277) (-151) 4096) (.box (-277) (-149) 4096)),by decide +kernel⟩

private theorem part3n57 : Verified (leaf row3 359600 550000 960700) (-139) (-73) 2048 :=
  ⟨(.split (.box (-279) (-147) 4096) (.box (-279) (-145) 4096) (.box (-277) (-147) 4096) (.box (-277) (-145) 4096)),by decide +kernel⟩

private theorem part3n58 : Verified (leaf row3 359600 550000 960700) (-137) (-75) 2048 :=
  ⟨(.split (.box (-275) (-151) 4096) (.box (-275) (-149) 4096) (.box (-273) (-151) 4096) (.box (-273) (-149) 4096)),by decide +kernel⟩

private theorem part3n60 : Verified (leaf row3 359600 550000 960700) (-275) (-147) 4096 :=
  ⟨(.split (.box (-551) (-295) 8192) (.box (-551) (-293) 8192) (.box (-549) (-295) 8192) (.box (-549) (-293) 8192)),by decide +kernel⟩

private theorem part3n61 : Verified (leaf row3 359600 550000 960700) (-275) (-145) 4096 :=
  ⟨(.split (.box (-551) (-291) 8192) (.box (-551) (-289) 8192) (.box (-549) (-291) 8192) (.box (-549) (-289) 8192)),by decide +kernel⟩

private theorem part3n62 : Verified (leaf row3 359600 550000 960700) (-273) (-147) 4096 :=
  ⟨(.split (.box (-547) (-295) 8192) (.box (-547) (-293) 8192) (.box (-545) (-295) 8192) (.box (-545) (-293) 8192)),by decide +kernel⟩

private theorem part3n63 : Verified (leaf row3 359600 550000 960700) (-273) (-145) 4096 :=
  ⟨(.split (.box (-547) (-291) 8192) (.split (.box (-1095) (-579) 16384) (.box (-1095) (-577) 16384) (.box (-1093) (-579) 16384) (.box (-1093) (-577) 16384)) (.box (-545) (-291) 8192) (.split (.box (-1091) (-579) 16384) (.box (-1091) (-577) 16384) (.box (-1089) (-579) 16384) (.box (-1089) (-577) 16384))),by decide +kernel⟩

private theorem part3n59 : Verified (leaf row3 359600 550000 960700) (-137) (-73) 2048 :=
  branch (-137) (-73) 2048 part3n60 part3n61 part3n62 part3n63

private theorem part3n55 : Verified (leaf row3 359600 550000 960700) (-69) (-37) 1024 :=
  branch (-69) (-37) 1024 part3n56 part3n57 part3n58 part3n59

private theorem part3n51 : Verified (leaf row3 359600 550000 960700) (-35) (-19) 512 :=
  branch (-35) (-19) 512 part3n52 part3n53 part3n54 part3n55

private theorem part3n65 : Verified (leaf row3 359600 550000 960700) (-71) (-35) 1024 :=
  ⟨(.split (.box (-143) (-71) 2048) (.box (-143) (-69) 2048) (.box (-141) (-71) 2048) (.box (-141) (-69) 2048)),by decide +kernel⟩

private theorem part3n66 : Verified (leaf row3 359600 550000 960700) (-71) (-33) 1024 :=
  ⟨(.box (-71) (-33) 1024),by decide +kernel⟩

private theorem part3n68 : Verified (leaf row3 359600 550000 960700) (-139) (-71) 2048 :=
  ⟨(.split (.box (-279) (-143) 4096) (.box (-279) (-141) 4096) (.box (-277) (-143) 4096) (.box (-277) (-141) 4096)),by decide +kernel⟩

private theorem part3n69 : Verified (leaf row3 359600 550000 960700) (-139) (-69) 2048 :=
  ⟨(.split (.box (-279) (-139) 4096) (.box (-279) (-137) 4096) (.box (-277) (-139) 4096) (.box (-277) (-137) 4096)),by decide +kernel⟩

private theorem part3n71 : Verified (leaf row3 359600 550000 960700) (-275) (-143) 4096 :=
  ⟨(.split (.box (-551) (-287) 8192) (.box (-551) (-285) 8192) (.split (.box (-1099) (-575) 16384) (.box (-1099) (-573) 16384) (.box (-1097) (-575) 16384) (.box (-1097) (-573) 16384)) (.split (.box (-1099) (-571) 16384) (.box (-1099) (-569) 16384) (.box (-1097) (-571) 16384) (.box (-1097) (-569) 16384))),by decide +kernel⟩

private theorem part3n72 : Verified (leaf row3 359600 550000 960700) (-275) (-141) 4096 :=
  ⟨(.split (.box (-551) (-283) 8192) (.box (-551) (-281) 8192) (.box (-549) (-283) 8192) (.box (-549) (-281) 8192)),by decide +kernel⟩

private theorem part3n75 : Verified (leaf row3 359600 550000 960700) (-1095) (-575) 16384 :=
  ⟨(.split (.box (-2191) (-1151) 32768) (.box (-2191) (-1149) 32768) (.box (-2189) (-1151) 32768) (.box (-2189) (-1149) 32768)),by decide +kernel⟩

private theorem part3n76 : Verified (leaf row3 359600 550000 960700) (-1095) (-573) 16384 :=
  ⟨(.split (.box (-2191) (-1147) 32768) (.box (-2191) (-1145) 32768) (.box (-2189) (-1147) 32768) (.box (-2189) (-1145) 32768)),by decide +kernel⟩

private theorem part3n77 : Verified (leaf row3 359600 550000 960700) (-1093) (-575) 16384 :=
  ⟨(.split (.box (-2187) (-1151) 32768) (.box (-2187) (-1149) 32768) (.box (-2185) (-1151) 32768) (.box (-2185) (-1149) 32768)),by decide +kernel⟩

private theorem part3n79 : Verified (leaf row3 359600 550000 960700) (-2187) (-1147) 32768 :=
  ⟨(.split (.box (-4375) (-2295) 65536) (.box (-4375) (-2293) 65536) (.box (-4373) (-2295) 65536) (.box (-4373) (-2293) 65536)),by decide +kernel⟩

private theorem part3n80 : Verified (leaf row3 359600 550000 960700) (-2187) (-1145) 32768 :=
  ⟨(.split (.box (-4375) (-2291) 65536) (.box (-4375) (-2289) 65536) (.box (-4373) (-2291) 65536) (.box (-4373) (-2289) 65536)),by decide +kernel⟩

private theorem part3n81 : Verified (leaf row3 359600 550000 960700) (-2185) (-1147) 32768 :=
  ⟨(.split (.box (-4371) (-2295) 65536) (.box (-4371) (-2293) 65536) (.box (-4369) (-2295) 65536) (.box (-4369) (-2293) 65536)),by decide +kernel⟩

private theorem part3n83 : Verified (leaf row3 359600 550000 960700) (-4371) (-2291) 65536 :=
  ⟨(.split (.box (-8743) (-4583) 131072) (.box (-8743) (-4581) 131072) (.box (-8741) (-4583) 131072) (.box (-8741) (-4581) 131072)),by decide +kernel⟩

private theorem part3n84 : Verified (leaf row3 359600 550000 960700) (-4371) (-2289) 65536 :=
  ⟨(.split (.box (-8743) (-4579) 131072) (.box (-8743) (-4577) 131072) (.box (-8741) (-4579) 131072) (.split (.box (-17483) (-9155) 262144) (.box (-17483) (-9153) 262144) (.box (-17481) (-9155) 262144) (.box (-17481) (-9153) 262144))),by decide +kernel⟩

private theorem part3n85 : Verified (leaf row3 359600 550000 960700) (-4369) (-2291) 65536 :=
  ⟨(.split (.box (-8739) (-4583) 131072) (.box (-8739) (-4581) 131072) (.box (-8737) (-4583) 131072) (.box (-8737) (-4581) 131072)),by decide +kernel⟩

private theorem part3n86 : Verified (leaf row3 359600 550000 960700) (-4369) (-2289) 65536 :=
  ⟨(.split (.box (-8739) (-4579) 131072) (.split (.box (-17479) (-9155) 262144) (.box (-17479) (-9153) 262144) (.box (-17477) (-9155) 262144) (.box (-17477) (-9153) 262144)) (.box (-8737) (-4579) 131072) (.box (-8737) (-4577) 131072)),by decide +kernel⟩

private theorem part3n82 : Verified (leaf row3 359600 550000 960700) (-2185) (-1145) 32768 :=
  branch (-2185) (-1145) 32768 part3n83 part3n84 part3n85 part3n86

private theorem part3n78 : Verified (leaf row3 359600 550000 960700) (-1093) (-573) 16384 :=
  branch (-1093) (-573) 16384 part3n79 part3n80 part3n81 part3n82

private theorem part3n74 : Verified (leaf row3 359600 550000 960700) (-547) (-287) 8192 :=
  branch (-547) (-287) 8192 part3n75 part3n76 part3n77 part3n78

private theorem part3n88 : Verified (leaf row3 359600 550000 960700) (-1095) (-571) 16384 :=
  ⟨(.split (.box (-2191) (-1143) 32768) (.box (-2191) (-1141) 32768) (.box (-2189) (-1143) 32768) (.box (-2189) (-1141) 32768)),by decide +kernel⟩

private theorem part3n89 : Verified (leaf row3 359600 550000 960700) (-1095) (-569) 16384 :=
  ⟨(.box (-1095) (-569) 16384),by decide +kernel⟩

private theorem part3n91 : Verified (leaf row3 359600 550000 960700) (-2187) (-1143) 32768 :=
  ⟨(.split (.box (-4375) (-2287) 65536) (.box (-4375) (-2285) 65536) (.split (.box (-8747) (-4575) 131072) (.box (-8747) (-4573) 131072) (.box (-8745) (-4575) 131072) (.box (-8745) (-4573) 131072)) (.box (-4373) (-2285) 65536)),by decide +kernel⟩

private theorem part3n92 : Verified (leaf row3 359600 550000 960700) (-2187) (-1141) 32768 :=
  ⟨(.split (.box (-4375) (-2283) 65536) (.box (-4375) (-2281) 65536) (.box (-4373) (-2283) 65536) (.box (-4373) (-2281) 65536)),by decide +kernel⟩

private theorem part3n95 : Verified (leaf row3 359600 550000 960700) (-8743) (-4575) 131072 :=
  ⟨(.split (.box (-17487) (-9151) 262144) (.box (-17487) (-9149) 262144) (.box (-17485) (-9151) 262144) (.box (-17485) (-9149) 262144)),by decide +kernel⟩

private theorem part3n96 : Verified (leaf row3 359600 550000 960700) (-8743) (-4573) 131072 :=
  ⟨(.box (-8743) (-4573) 131072),by decide +kernel⟩

private theorem part3n98 : Verified (leaf row3 359600 550000 960700) (-17483) (-9151) 262144 :=
  ⟨(.split (.box (-34967) (-18303) 524288) (.box (-34967) (-18301) 524288) (.box (-34965) (-18303) 524288) (.box (-34965) (-18301) 524288)),by decide +kernel⟩

private theorem part3n99 : Verified (leaf row3 359600 550000 960700) (-17483) (-9149) 262144 :=
  ⟨(.split (.box (-34967) (-18299) 524288) (.box (-34967) (-18297) 524288) (.box (-34965) (-18299) 524288) (.box (-34965) (-18297) 524288)),by decide +kernel⟩

private theorem part3n100 : Verified (leaf row3 359600 550000 960700) (-17481) (-9151) 262144 :=
  ⟨(.split (.box (-34963) (-18303) 524288) (.split (.box (-69927) (-36603) 1048576) (.box (-69927) (-36601) 1048576) (.box (-69925) (-36603) 1048576) (.box (-69925) (-36601) 1048576)) (.box (-34961) (-18303) 524288) (.split (.box (-69923) (-36603) 1048576) (.box (-69923) (-36601) 1048576) (.box (-69921) (-36603) 1048576) (.box (-69921) (-36601) 1048576))),by decide +kernel⟩

private theorem part3n102 : Verified (leaf row3 359600 550000 960700) (-34963) (-18299) 524288 :=
  ⟨(.split (.box (-69927) (-36599) 1048576) (.box (-69927) (-36597) 1048576) (.box (-69925) (-36599) 1048576) (.box (-69925) (-36597) 1048576)),by decide +kernel⟩

private theorem part3n103 : Verified (leaf row3 359600 550000 960700) (-34963) (-18297) 524288 :=
  ⟨(.split (.box (-69927) (-36595) 1048576) (.box (-69927) (-36593) 1048576) (.box (-69925) (-36595) 1048576) (.box (-69925) (-36593) 1048576)),by decide +kernel⟩

private theorem part3n104 : Verified (leaf row3 359600 550000 960700) (-34961) (-18299) 524288 :=
  ⟨(.split (.box (-69923) (-36599) 1048576) (.split (.box (-139847) (-73195) 2097152) (.box (-139847) (-73193) 2097152) (.box (-139845) (-73195) 2097152) (.box (-139845) (-73193) 2097152)) (.box (-69921) (-36599) 1048576) (.split (.box (-139843) (-73195) 2097152) (.box (-139843) (-73193) 2097152) (.box (-139841) (-73195) 2097152) (.box (-139841) (-73193) 2097152))),by decide +kernel⟩

private theorem part3n106 : Verified (leaf row3 359600 550000 960700) (-69923) (-36595) 1048576 :=
  ⟨(.split (.box (-139847) (-73191) 2097152) (.box (-139847) (-73189) 2097152) (.box (-139845) (-73191) 2097152) (.box (-139845) (-73189) 2097152)),by decide +kernel⟩

private theorem part3n107 : Verified (leaf row3 359600 550000 960700) (-69923) (-36593) 1048576 :=
  ⟨(.split (.box (-139847) (-73187) 2097152) (.box (-139847) (-73185) 2097152) (.box (-139845) (-73187) 2097152) (.box (-139845) (-73185) 2097152)),by decide +kernel⟩

private theorem part3n108 : Verified (leaf row3 359600 550000 960700) (-69921) (-36595) 1048576 :=
  ⟨(.split (.box (-139843) (-73191) 2097152) (.box (-139843) (-73189) 2097152) (.box (-139841) (-73191) 2097152) (.box (-139841) (-73189) 2097152)),by decide +kernel⟩

private theorem part3n109 : Verified (leaf row3 359600 550000 960700) (-69921) (-36593) 1048576 :=
  ⟨(.split (.box (-139843) (-73187) 2097152) (.box (-139843) (-73185) 2097152) (.box (-139841) (-73187) 2097152) (.box (-139841) (-73185) 2097152)),by decide +kernel⟩

private theorem part3n105 : Verified (leaf row3 359600 550000 960700) (-34961) (-18297) 524288 :=
  branch (-34961) (-18297) 524288 part3n106 part3n107 part3n108 part3n109

private theorem part3n101 : Verified (leaf row3 359600 550000 960700) (-17481) (-9149) 262144 :=
  branch (-17481) (-9149) 262144 part3n102 part3n103 part3n104 part3n105

private theorem part3n97 : Verified (leaf row3 359600 550000 960700) (-8741) (-4575) 131072 :=
  branch (-8741) (-4575) 131072 part3n98 part3n99 part3n100 part3n101

private theorem part3n111 : Verified (leaf row3 359600 550000 960700) (-17483) (-9147) 262144 :=
  ⟨(.split (.box (-34967) (-18295) 524288) (.box (-34967) (-18293) 524288) (.box (-34965) (-18295) 524288) (.box (-34965) (-18293) 524288)),by decide +kernel⟩

private theorem part3n112 : Verified (leaf row3 359600 550000 960700) (-17483) (-9145) 262144 :=
  ⟨(.box (-17483) (-9145) 262144),by decide +kernel⟩

private theorem part3n113 : Verified (leaf row3 359600 550000 960700) (-17481) (-9147) 262144 :=
  ⟨(.split (.split (.box (-69927) (-36591) 1048576) (.box (-69927) (-36589) 1048576) (.box (-69925) (-36591) 1048576) (.box (-69925) (-36589) 1048576)) (.box (-34963) (-18293) 524288) (.split (.box (-69923) (-36591) 1048576) (.box (-69923) (-36589) 1048576) (.box (-69921) (-36591) 1048576) (.box (-69921) (-36589) 1048576)) (.split (.box (-69923) (-36587) 1048576) (.box (-69923) (-36585) 1048576) (.box (-69921) (-36587) 1048576) (.box (-69921) (-36585) 1048576))),by decide +kernel⟩

private theorem part3n114 : Verified (leaf row3 359600 550000 960700) (-17481) (-9145) 262144 :=
  ⟨(.split (.box (-34963) (-18291) 524288) (.box (-34963) (-18289) 524288) (.box (-34961) (-18291) 524288) (.box (-34961) (-18289) 524288)),by decide +kernel⟩

private theorem part3n110 : Verified (leaf row3 359600 550000 960700) (-8741) (-4573) 131072 :=
  branch (-8741) (-4573) 131072 part3n111 part3n112 part3n113 part3n114

private theorem part3n94 : Verified (leaf row3 359600 550000 960700) (-4371) (-2287) 65536 :=
  branch (-4371) (-2287) 65536 part3n95 part3n96 part3n97 part3n110

private theorem part3n115 : Verified (leaf row3 359600 550000 960700) (-4371) (-2285) 65536 :=
  ⟨(.split (.box (-8743) (-4571) 131072) (.box (-8743) (-4569) 131072) (.split (.box (-17483) (-9143) 262144) (.box (-17483) (-9141) 262144) (.box (-17481) (-9143) 262144) (.box (-17481) (-9141) 262144)) (.box (-8741) (-4569) 131072)),by decide +kernel⟩

private theorem part3n118 : Verified (leaf row3 359600 550000 960700) (-17479) (-9151) 262144 :=
  ⟨(.split (.box (-34959) (-18303) 524288) (.box (-34959) (-18301) 524288) (.box (-34957) (-18303) 524288) (.box (-34957) (-18301) 524288)),by decide +kernel⟩

private theorem part3n119 : Verified (leaf row3 359600 550000 960700) (-17479) (-9149) 262144 :=
  ⟨(.split (.split (.box (-69919) (-36599) 1048576) (.box (-69919) (-36597) 1048576) (.box (-69917) (-36599) 1048576) (.box (-69917) (-36597) 1048576)) (.split (.box (-69919) (-36595) 1048576) (.box (-69919) (-36593) 1048576) (.box (-69917) (-36595) 1048576) (.box (-69917) (-36593) 1048576)) (.box (-34957) (-18299) 524288) (.box (-34957) (-18297) 524288)),by decide +kernel⟩

private theorem part3n120 : Verified (leaf row3 359600 550000 960700) (-17477) (-9151) 262144 :=
  ⟨(.box (-17477) (-9151) 262144),by decide +kernel⟩

private theorem part3n121 : Verified (leaf row3 359600 550000 960700) (-17477) (-9149) 262144 :=
  ⟨(.box (-17477) (-9149) 262144),by decide +kernel⟩

private theorem part3n117 : Verified (leaf row3 359600 550000 960700) (-8739) (-4575) 131072 :=
  branch (-8739) (-4575) 131072 part3n118 part3n119 part3n120 part3n121

private theorem part3n122 : Verified (leaf row3 359600 550000 960700) (-8739) (-4573) 131072 :=
  ⟨(.split (.split (.split (.box (-69919) (-36591) 1048576) (.box (-69919) (-36589) 1048576) (.box (-69917) (-36591) 1048576) (.box (-69917) (-36589) 1048576)) (.box (-34959) (-18293) 524288) (.box (-34957) (-18295) 524288) (.box (-34957) (-18293) 524288)) (.split (.box (-34959) (-18291) 524288) (.box (-34959) (-18289) 524288) (.box (-34957) (-18291) 524288) (.box (-34957) (-18289) 524288)) (.box (-17477) (-9147) 262144) (.box (-17477) (-9145) 262144)),by decide +kernel⟩

private theorem part3n123 : Verified (leaf row3 359600 550000 960700) (-8737) (-4575) 131072 :=
  ⟨(.box (-8737) (-4575) 131072),by decide +kernel⟩

private theorem part3n124 : Verified (leaf row3 359600 550000 960700) (-8737) (-4573) 131072 :=
  ⟨(.box (-8737) (-4573) 131072),by decide +kernel⟩

private theorem part3n116 : Verified (leaf row3 359600 550000 960700) (-4369) (-2287) 65536 :=
  branch (-4369) (-2287) 65536 part3n117 part3n122 part3n123 part3n124

private theorem part3n125 : Verified (leaf row3 359600 550000 960700) (-4369) (-2285) 65536 :=
  ⟨(.split (.split (.box (-17479) (-9143) 262144) (.box (-17479) (-9141) 262144) (.box (-17477) (-9143) 262144) (.box (-17477) (-9141) 262144)) (.box (-8739) (-4569) 131072) (.box (-8737) (-4571) 131072) (.box (-8737) (-4569) 131072)),by decide +kernel⟩

private theorem part3n93 : Verified (leaf row3 359600 550000 960700) (-2185) (-1143) 32768 :=
  branch (-2185) (-1143) 32768 part3n94 part3n115 part3n116 part3n125

private theorem part3n126 : Verified (leaf row3 359600 550000 960700) (-2185) (-1141) 32768 :=
  ⟨(.split (.split (.box (-8743) (-4567) 131072) (.box (-8743) (-4565) 131072) (.box (-8741) (-4567) 131072) (.box (-8741) (-4565) 131072)) (.box (-4371) (-2281) 65536) (.split (.box (-8739) (-4567) 131072) (.box (-8739) (-4565) 131072) (.box (-8737) (-4567) 131072) (.box (-8737) (-4565) 131072)) (.box (-4369) (-2281) 65536)),by decide +kernel⟩

private theorem part3n90 : Verified (leaf row3 359600 550000 960700) (-1093) (-571) 16384 :=
  branch (-1093) (-571) 16384 part3n91 part3n92 part3n93 part3n126

private theorem part3n127 : Verified (leaf row3 359600 550000 960700) (-1093) (-569) 16384 :=
  ⟨(.split (.box (-2187) (-1139) 32768) (.box (-2187) (-1137) 32768) (.split (.box (-4371) (-2279) 65536) (.box (-4371) (-2277) 65536) (.box (-4369) (-2279) 65536) (.box (-4369) (-2277) 65536)) (.box (-2185) (-1137) 32768)),by decide +kernel⟩

private theorem part3n87 : Verified (leaf row3 359600 550000 960700) (-547) (-285) 8192 :=
  branch (-547) (-285) 8192 part3n88 part3n89 part3n90 part3n127

private theorem part3n128 : Verified (leaf row3 359600 550000 960700) (-545) (-287) 8192 :=
  ⟨(.split (.split (.box (-2183) (-1151) 32768) (.box (-2183) (-1149) 32768) (.box (-2181) (-1151) 32768) (.box (-2181) (-1149) 32768)) (.split (.box (-2183) (-1147) 32768) (.split (.box (-4367) (-2291) 65536) (.box (-4367) (-2289) 65536) (.box (-4365) (-2291) 65536) (.box (-4365) (-2289) 65536)) (.box (-2181) (-1147) 32768) (.box (-2181) (-1145) 32768)) (.box (-1089) (-575) 16384) (.box (-1089) (-573) 16384)),by decide +kernel⟩

private theorem part3n130 : Verified (leaf row3 359600 550000 960700) (-1091) (-571) 16384 :=
  ⟨(.split (.split (.box (-4367) (-2287) 65536) (.box (-4367) (-2285) 65536) (.box (-4365) (-2287) 65536) (.box (-4365) (-2285) 65536)) (.split (.box (-4367) (-2283) 65536) (.box (-4367) (-2281) 65536) (.box (-4365) (-2283) 65536) (.box (-4365) (-2281) 65536)) (.box (-2181) (-1143) 32768) (.box (-2181) (-1141) 32768)),by decide +kernel⟩

private theorem part3n131 : Verified (leaf row3 359600 550000 960700) (-1091) (-569) 16384 :=
  ⟨(.split (.box (-2183) (-1139) 32768) (.box (-2183) (-1137) 32768) (.box (-2181) (-1139) 32768) (.box (-2181) (-1137) 32768)),by decide +kernel⟩

private theorem part3n132 : Verified (leaf row3 359600 550000 960700) (-1089) (-571) 16384 :=
  ⟨(.box (-1089) (-571) 16384),by decide +kernel⟩

private theorem part3n133 : Verified (leaf row3 359600 550000 960700) (-1089) (-569) 16384 :=
  ⟨(.box (-1089) (-569) 16384),by decide +kernel⟩

private theorem part3n129 : Verified (leaf row3 359600 550000 960700) (-545) (-285) 8192 :=
  branch (-545) (-285) 8192 part3n130 part3n131 part3n132 part3n133

private theorem part3n73 : Verified (leaf row3 359600 550000 960700) (-273) (-143) 4096 :=
  branch (-273) (-143) 4096 part3n74 part3n87 part3n128 part3n129

private theorem part3n134 : Verified (leaf row3 359600 550000 960700) (-273) (-141) 4096 :=
  ⟨(.split (.split (.box (-1095) (-567) 16384) (.box (-1095) (-565) 16384) (.split (.box (-2187) (-1135) 32768) (.box (-2187) (-1133) 32768) (.box (-2185) (-1135) 32768) (.box (-2185) (-1133) 32768)) (.box (-1093) (-565) 16384)) (.box (-547) (-281) 8192) (.split (.box (-1091) (-567) 16384) (.box (-1091) (-565) 16384) (.box (-1089) (-567) 16384) (.box (-1089) (-565) 16384)) (.box (-545) (-281) 8192)),by decide +kernel⟩

private theorem part3n70 : Verified (leaf row3 359600 550000 960700) (-137) (-71) 2048 :=
  branch (-137) (-71) 2048 part3n71 part3n72 part3n73 part3n134

private theorem part3n135 : Verified (leaf row3 359600 550000 960700) (-137) (-69) 2048 :=
  ⟨(.split (.box (-275) (-139) 4096) (.box (-275) (-137) 4096) (.split (.box (-547) (-279) 8192) (.box (-547) (-277) 8192) (.box (-545) (-279) 8192) (.box (-545) (-277) 8192)) (.box (-273) (-137) 4096)),by decide +kernel⟩

private theorem part3n67 : Verified (leaf row3 359600 550000 960700) (-69) (-35) 1024 :=
  branch (-69) (-35) 1024 part3n68 part3n69 part3n70 part3n135

private theorem part3n136 : Verified (leaf row3 359600 550000 960700) (-69) (-33) 1024 :=
  ⟨(.split (.box (-139) (-67) 2048) (.box (-139) (-65) 2048) (.split (.box (-275) (-135) 4096) (.box (-275) (-133) 4096) (.box (-273) (-135) 4096) (.box (-273) (-133) 4096)) (.box (-137) (-65) 2048)),by decide +kernel⟩

private theorem part3n64 : Verified (leaf row3 359600 550000 960700) (-35) (-17) 512 :=
  branch (-35) (-17) 512 part3n65 part3n66 part3n67 part3n136

private theorem part3n138 : Verified (leaf row3 359600 550000 960700) (-67) (-39) 1024 :=
  ⟨(.split (.box (-135) (-79) 2048) (.box (-135) (-77) 2048) (.box (-133) (-79) 2048) (.box (-133) (-77) 2048)),by decide +kernel⟩

private theorem part3n139 : Verified (leaf row3 359600 550000 960700) (-67) (-37) 1024 :=
  ⟨(.split (.split (.box (-271) (-151) 4096) (.box (-271) (-149) 4096) (.box (-269) (-151) 4096) (.box (-269) (-149) 4096)) (.split (.box (-271) (-147) 4096) (.split (.box (-543) (-291) 8192) (.box (-543) (-289) 8192) (.box (-541) (-291) 8192) (.box (-541) (-289) 8192)) (.box (-269) (-147) 4096) (.box (-269) (-145) 4096)) (.box (-133) (-75) 2048) (.box (-133) (-73) 2048)),by decide +kernel⟩

private theorem part3n140 : Verified (leaf row3 359600 550000 960700) (-65) (-39) 1024 :=
  ⟨(.box (-65) (-39) 1024),by decide +kernel⟩

private theorem part3n141 : Verified (leaf row3 359600 550000 960700) (-65) (-37) 1024 :=
  ⟨(.box (-65) (-37) 1024),by decide +kernel⟩

private theorem part3n137 : Verified (leaf row3 359600 550000 960700) (-33) (-19) 512 :=
  branch (-33) (-19) 512 part3n138 part3n139 part3n140 part3n141

private theorem part3n144 : Verified (leaf row3 359600 550000 960700) (-135) (-71) 2048 :=
  ⟨(.split (.split (.box (-543) (-287) 8192) (.box (-543) (-285) 8192) (.box (-541) (-287) 8192) (.box (-541) (-285) 8192)) (.split (.box (-543) (-283) 8192) (.box (-543) (-281) 8192) (.box (-541) (-283) 8192) (.box (-541) (-281) 8192)) (.box (-269) (-143) 4096) (.box (-269) (-141) 4096)),by decide +kernel⟩

private theorem part3n145 : Verified (leaf row3 359600 550000 960700) (-135) (-69) 2048 :=
  ⟨(.split (.split (.box (-543) (-279) 8192) (.box (-543) (-277) 8192) (.box (-541) (-279) 8192) (.box (-541) (-277) 8192)) (.box (-271) (-137) 4096) (.box (-269) (-139) 4096) (.box (-269) (-137) 4096)),by decide +kernel⟩

private theorem part3n146 : Verified (leaf row3 359600 550000 960700) (-133) (-71) 2048 :=
  ⟨(.box (-133) (-71) 2048),by decide +kernel⟩

private theorem part3n147 : Verified (leaf row3 359600 550000 960700) (-133) (-69) 2048 :=
  ⟨(.box (-133) (-69) 2048),by decide +kernel⟩

private theorem part3n143 : Verified (leaf row3 359600 550000 960700) (-67) (-35) 1024 :=
  branch (-67) (-35) 1024 part3n144 part3n145 part3n146 part3n147

private theorem part3n148 : Verified (leaf row3 359600 550000 960700) (-67) (-33) 1024 :=
  ⟨(.split (.box (-135) (-67) 2048) (.box (-135) (-65) 2048) (.box (-133) (-67) 2048) (.box (-133) (-65) 2048)),by decide +kernel⟩

private theorem part3n149 : Verified (leaf row3 359600 550000 960700) (-65) (-35) 1024 :=
  ⟨(.box (-65) (-35) 1024),by decide +kernel⟩

private theorem part3n150 : Verified (leaf row3 359600 550000 960700) (-65) (-33) 1024 :=
  ⟨(.box (-65) (-33) 1024),by decide +kernel⟩

private theorem part3n142 : Verified (leaf row3 359600 550000 960700) (-33) (-17) 512 :=
  branch (-33) (-17) 512 part3n143 part3n148 part3n149 part3n150

private theorem part3n50 : Verified (leaf row3 359600 550000 960700) (-17) (-9) 256 :=
  branch (-17) (-9) 256 part3n51 part3n64 part3n137 part3n142

private theorem part3n46 : Verified (leaf row3 359600 550000 960700) (-9) (-5) 128 :=
  branch (-9) (-5) 128 part3n47 part3n48 part3n49 part3n50

private theorem part3n38 : Verified (leaf row3 359600 550000 960700) (-5) (-3) 64 :=
  branch (-5) (-3) 64 part3n39 part3n40 part3n41 part3n46

private theorem part3n152 : Verified (leaf row3 359600 550000 960700) (-11) (-3) 128 :=
  ⟨(.split (.box (-23) (-7) 256) (.box (-23) (-5) 256) (.box (-21) (-7) 256) (.box (-21) (-5) 256)),by decide +kernel⟩

private theorem part3n153 : Verified (leaf row3 359600 550000 960700) (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem part3n155 : Verified (leaf row3 359600 550000 960700) (-19) (-7) 256 :=
  ⟨(.split (.box (-39) (-15) 512) (.box (-39) (-13) 512) (.split (.box (-75) (-31) 1024) (.box (-75) (-29) 1024) (.box (-73) (-31) 1024) (.box (-73) (-29) 1024)) (.box (-37) (-13) 512)),by decide +kernel⟩

private theorem part3n156 : Verified (leaf row3 359600 550000 960700) (-19) (-5) 256 :=
  ⟨(.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)),by decide +kernel⟩

private theorem part3n158 : Verified (leaf row3 359600 550000 960700) (-35) (-15) 512 :=
  ⟨(.split (.box (-71) (-31) 1024) (.box (-71) (-29) 1024) (.split (.box (-139) (-63) 2048) (.box (-139) (-61) 2048) (.box (-137) (-63) 2048) (.box (-137) (-61) 2048)) (.box (-69) (-29) 1024)),by decide +kernel⟩

private theorem part3n159 : Verified (leaf row3 359600 550000 960700) (-35) (-13) 512 :=
  ⟨(.split (.box (-71) (-27) 1024) (.box (-71) (-25) 1024) (.box (-69) (-27) 1024) (.box (-69) (-25) 1024)),by decide +kernel⟩

private theorem part3n160 : Verified (leaf row3 359600 550000 960700) (-33) (-15) 512 :=
  ⟨(.split (.box (-67) (-31) 1024) (.box (-67) (-29) 1024) (.box (-65) (-31) 1024) (.box (-65) (-29) 1024)),by decide +kernel⟩

private theorem part3n161 : Verified (leaf row3 359600 550000 960700) (-33) (-13) 512 :=
  ⟨(.split (.box (-67) (-27) 1024) (.box (-67) (-25) 1024) (.box (-65) (-27) 1024) (.box (-65) (-25) 1024)),by decide +kernel⟩

private theorem part3n157 : Verified (leaf row3 359600 550000 960700) (-17) (-7) 256 :=
  branch (-17) (-7) 256 part3n158 part3n159 part3n160 part3n161

private theorem part3n162 : Verified (leaf row3 359600 550000 960700) (-17) (-5) 256 :=
  ⟨(.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512)),by decide +kernel⟩

private theorem part3n154 : Verified (leaf row3 359600 550000 960700) (-9) (-3) 128 :=
  branch (-9) (-3) 128 part3n155 part3n156 part3n157 part3n162

private theorem part3n163 : Verified (leaf row3 359600 550000 960700) (-9) (-1) 128 :=
  ⟨(.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.split (.box (-35) (-7) 512) (.box (-35) (-5) 512) (.box (-33) (-7) 512) (.box (-33) (-5) 512)) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem part3n151 : Verified (leaf row3 359600 550000 960700) (-5) (-1) 64 :=
  branch (-5) (-1) 64 part3n152 part3n153 part3n154 part3n163

private theorem part3n35 : Verified (leaf row3 359600 550000 960700) (-3) (-1) 32 :=
  branch (-3) (-1) 32 part3n36 part3n37 part3n38 part3n151

private theorem part3n164 : Verified (leaf row3 359600 550000 960700) (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.split (.box (-31) (-35) 512) (.box (-31) (-33) 512) (.box (-29) (-35) 512) (.box (-29) (-33) 512)) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem part3n166 : Verified (leaf row3 359600 550000 960700) (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.split (.box (-31) (-19) 512) (.box (-31) (-17) 512) (.box (-29) (-19) 512) (.box (-29) (-17) 512)) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.box (-5) (-5) 128)),by decide +kernel⟩

private theorem part3n168 : Verified (leaf row3 359600 550000 960700) (-7) (-3) 128 :=
  ⟨(.split (.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.box (-13) (-7) 256) (.box (-13) (-5) 256)),by decide +kernel⟩

private theorem part3n169 : Verified (leaf row3 359600 550000 960700) (-7) (-1) 128 :=
  ⟨(.split (.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)) (.split (.box (-31) (-3) 512) (.box (-31) (-1) 512) (.box (-29) (-3) 512) (.box (-29) (-1) 512)) (.box (-13) (-3) 256) (.split (.box (-27) (-3) 512) (.box (-27) (-1) 512) (.box (-25) (-3) 512) (.box (-25) (-1) 512))),by decide +kernel⟩

private theorem part3n170 : Verified (leaf row3 359600 550000 960700) (-5) (-3) 128 :=
  ⟨(.box (-5) (-3) 128),by decide +kernel⟩

private theorem part3n171 : Verified (leaf row3 359600 550000 960700) (-5) (-1) 128 :=
  ⟨(.split (.box (-11) (-3) 256) (.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)) (.box (-9) (-3) 256) (.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512))),by decide +kernel⟩

private theorem part3n167 : Verified (leaf row3 359600 550000 960700) (-3) (-1) 64 :=
  branch (-3) (-1) 64 part3n168 part3n169 part3n170 part3n171

private theorem part3n172 : Verified (leaf row3 359600 550000 960700) (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.box (-3) (-5) 128) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem part3n174 : Verified (leaf row3 359600 550000 960700) (-3) (-3) 128 :=
  ⟨(.split (.box (-7) (-7) 256) (.box (-7) (-5) 256) (.box (-5) (-7) 256) (.box (-5) (-5) 256)),by decide +kernel⟩

private theorem part3n176 : Verified (leaf row3 359600 550000 960700) (-7) (-3) 256 :=
  ⟨(.box (-7) (-3) 256),by decide +kernel⟩

private theorem part3n177 : Verified (leaf row3 359600 550000 960700) (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.box (-13) (-3) 512) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem part3n178 : Verified (leaf row3 359600 550000 960700) (-5) (-3) 256 :=
  ⟨(.split (.box (-11) (-7) 512) (.box (-11) (-5) 512) (.box (-9) (-7) 512) (.box (-9) (-5) 512)),by decide +kernel⟩

private theorem part3n179 : Verified (leaf row3 359600 550000 960700) (-5) (-1) 256 :=
  ⟨(.split (.box (-11) (-3) 512) (.split (.box (-23) (-3) 1024) (.box (-23) (-1) 1024) (.box (-21) (-3) 1024) (.box (-21) (-1) 1024)) (.box (-9) (-3) 512) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem part3n175 : Verified (leaf row3 359600 550000 960700) (-3) (-1) 128 :=
  branch (-3) (-1) 128 part3n176 part3n177 part3n178 part3n179

private theorem part3n180 : Verified (leaf row3 359600 550000 960700) (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.box (-7) (-9) 512) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem part3n182 : Verified (leaf row3 359600 550000 960700) (-3) (-3) 256 :=
  ⟨(.split (.box (-7) (-7) 512) (.box (-7) (-5) 512) (.box (-5) (-7) 512) (.box (-5) (-5) 512)),by decide +kernel⟩

private theorem part3n183 : Verified (leaf row3 359600 550000 960700) (-3) (-1) 256 :=
  ⟨(.split (.box (-7) (-3) 512) (.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem part3n184 : Verified (leaf row3 359600 550000 960700) (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem part3n186 : Verified (leaf row3 359600 550000 960700) (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.box (-5) (-5) 1024)),by decide +kernel⟩

private theorem part3n187 : Verified (leaf row3 359600 550000 960700) (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.box (-9) (-5) 2048)) (.box (-5) (-1) 1024)),by decide +kernel⟩

private theorem part3n188 : Verified (leaf row3 359600 550000 960700) (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem part3n190 : Verified (leaf row3 359600 550000 960700) (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.box (-7) (-5) 2048) (.box (-5) (-7) 2048) (.box (-5) (-5) 2048)),by decide +kernel⟩

private theorem part3n192 : Verified (leaf row3 359600 550000 960700) (-7) (-3) 2048 :=
  ⟨(.box (-7) (-3) 2048),by decide +kernel⟩

private theorem part3n193 : Verified (leaf row3 359600 550000 960700) (-7) (-1) 2048 :=
  ⟨(.box (-7) (-1) 2048),by decide +kernel⟩

private theorem part3n194 : Verified (leaf row3 359600 550000 960700) (-5) (-3) 2048 :=
  ⟨(.split (.box (-11) (-7) 4096) (.box (-11) (-5) 4096) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)),by decide +kernel⟩

private theorem part3n195 : Verified (leaf row3 359600 550000 960700) (-5) (-1) 2048 :=
  ⟨(.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.split (.box (-19) (-7) 8192) (.box (-19) (-5) 8192) (.box (-17) (-7) 8192) (.box (-17) (-5) 8192)) (.split (.box (-19) (-3) 8192) (.box (-19) (-1) 8192) (.box (-17) (-3) 8192) (.box (-17) (-1) 8192))),by decide +kernel⟩

private theorem part3n191 : Verified (leaf row3 359600 550000 960700) (-3) (-1) 1024 :=
  branch (-3) (-1) 1024 part3n192 part3n193 part3n194 part3n195

private theorem part3n196 : Verified (leaf row3 359600 550000 960700) (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.split (.box (-7) (-11) 4096) (.box (-7) (-9) 4096) (.box (-5) (-11) 4096) (.box (-5) (-9) 4096)) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem part3n198 : Verified (leaf row3 359600 550000 960700) (-3) (-3) 2048 :=
  ⟨(.split (.box (-7) (-7) 4096) (.split (.box (-15) (-11) 8192) (.box (-15) (-9) 8192) (.box (-13) (-11) 8192) (.box (-13) (-9) 8192)) (.box (-5) (-7) 4096) (.split (.box (-11) (-11) 8192) (.box (-11) (-9) 8192) (.box (-9) (-11) 8192) (.box (-9) (-9) 8192))),by decide +kernel⟩

private theorem part3n200 : Verified (leaf row3 359600 550000 960700) (-7) (-3) 4096 :=
  ⟨(.split (.box (-15) (-7) 8192) (.box (-15) (-5) 8192) (.box (-13) (-7) 8192) (.split (.box (-27) (-11) 16384) (.box (-27) (-9) 16384) (.box (-25) (-11) 16384) (.box (-25) (-9) 16384))),by decide +kernel⟩

private theorem part3n201 : Verified (leaf row3 359600 550000 960700) (-7) (-1) 4096 :=
  ⟨(.split (.box (-15) (-3) 8192) (.box (-15) (-1) 8192) (.split (.box (-27) (-7) 16384) (.box (-27) (-5) 16384) (.box (-25) (-7) 16384) (.split (.box (-51) (-11) 32768) (.box (-51) (-9) 32768) (.box (-49) (-11) 32768) (.box (-49) (-9) 32768))) (.split (.box (-27) (-3) 16384) (.box (-27) (-1) 16384) (.box (-25) (-3) 16384) (.box (-25) (-1) 16384))),by decide +kernel⟩

private theorem part3n202 : Verified (leaf row3 359600 550000 960700) (-5) (-3) 4096 :=
  ⟨(.split (.box (-11) (-7) 8192) (.split (.box (-23) (-11) 16384) (.box (-23) (-9) 16384) (.box (-21) (-11) 16384) (.box (-21) (-9) 16384)) (.box (-9) (-7) 8192) (.split (.box (-19) (-11) 16384) (.box (-19) (-9) 16384) (.box (-17) (-11) 16384) (.box (-17) (-9) 16384))),by decide +kernel⟩

private theorem part3n205 : Verified (leaf row3 359600 550000 960700) (-23) (-7) 16384 :=
  ⟨(.split (.box (-47) (-15) 32768) (.box (-47) (-13) 32768) (.box (-45) (-15) 32768) (.box (-45) (-13) 32768)),by decide +kernel⟩

private theorem part3n206 : Verified (leaf row3 359600 550000 960700) (-23) (-5) 16384 :=
  ⟨(.split (.box (-47) (-11) 32768) (.box (-47) (-9) 32768) (.box (-45) (-11) 32768) (.box (-45) (-9) 32768)),by decide +kernel⟩

private theorem part3n207 : Verified (leaf row3 359600 550000 960700) (-21) (-7) 16384 :=
  ⟨(.split (.box (-43) (-15) 32768) (.box (-43) (-13) 32768) (.box (-41) (-15) 32768) (.box (-41) (-13) 32768)),by decide +kernel⟩

private theorem part3n208 : Verified (leaf row3 359600 550000 960700) (-21) (-5) 16384 :=
  ⟨(.split (.box (-43) (-11) 32768) (.split (.box (-87) (-19) 65536) (.box (-87) (-17) 65536) (.box (-85) (-19) 65536) (.box (-85) (-17) 65536)) (.box (-41) (-11) 32768) (.split (.box (-83) (-19) 65536) (.box (-83) (-17) 65536) (.box (-81) (-19) 65536) (.box (-81) (-17) 65536))),by decide +kernel⟩

private theorem part3n204 : Verified (leaf row3 359600 550000 960700) (-11) (-3) 8192 :=
  branch (-11) (-3) 8192 part3n205 part3n206 part3n207 part3n208

private theorem part3n210 : Verified (leaf row3 359600 550000 960700) (-23) (-3) 16384 :=
  ⟨(.split (.box (-47) (-7) 32768) (.box (-47) (-5) 32768) (.split (.box (-91) (-15) 65536) (.box (-91) (-13) 65536) (.box (-89) (-15) 65536) (.box (-89) (-13) 65536)) (.box (-45) (-5) 32768)),by decide +kernel⟩

private theorem part3n211 : Verified (leaf row3 359600 550000 960700) (-23) (-1) 16384 :=
  ⟨(.split (.box (-47) (-3) 32768) (.box (-47) (-1) 32768) (.box (-45) (-3) 32768) (.box (-45) (-1) 32768)),by decide +kernel⟩

private theorem part3n213 : Verified (leaf row3 359600 550000 960700) (-43) (-7) 32768 :=
  ⟨(.split (.box (-87) (-15) 65536) (.box (-87) (-13) 65536) (.box (-85) (-15) 65536) (.box (-85) (-13) 65536)),by decide +kernel⟩

private theorem part3n214 : Verified (leaf row3 359600 550000 960700) (-43) (-5) 32768 :=
  ⟨(.split (.box (-87) (-11) 65536) (.box (-87) (-9) 65536) (.box (-85) (-11) 65536) (.box (-85) (-9) 65536)),by decide +kernel⟩

private theorem part3n215 : Verified (leaf row3 359600 550000 960700) (-41) (-7) 32768 :=
  ⟨(.split (.box (-83) (-15) 65536) (.box (-83) (-13) 65536) (.box (-81) (-15) 65536) (.box (-81) (-13) 65536)),by decide +kernel⟩

private theorem part3n216 : Verified (leaf row3 359600 550000 960700) (-41) (-5) 32768 :=
  ⟨(.split (.box (-83) (-11) 65536) (.split (.box (-167) (-19) 131072) (.box (-167) (-17) 131072) (.box (-165) (-19) 131072) (.box (-165) (-17) 131072)) (.split (.box (-163) (-23) 131072) (.box (-163) (-21) 131072) (.box (-161) (-23) 131072) (.box (-161) (-21) 131072)) (.split (.box (-163) (-19) 131072) (.box (-163) (-17) 131072) (.box (-161) (-19) 131072) (.box (-161) (-17) 131072))),by decide +kernel⟩

private theorem part3n212 : Verified (leaf row3 359600 550000 960700) (-21) (-3) 16384 :=
  branch (-21) (-3) 16384 part3n213 part3n214 part3n215 part3n216

private theorem part3n218 : Verified (leaf row3 359600 550000 960700) (-43) (-3) 32768 :=
  ⟨(.split (.box (-87) (-7) 65536) (.box (-87) (-5) 65536) (.box (-85) (-7) 65536) (.box (-85) (-5) 65536)),by decide +kernel⟩

private theorem part3n219 : Verified (leaf row3 359600 550000 960700) (-43) (-1) 32768 :=
  ⟨(.box (-43) (-1) 32768),by decide +kernel⟩

private theorem part3n220 : Verified (leaf row3 359600 550000 960700) (-41) (-3) 32768 :=
  ⟨(.split (.split (.box (-167) (-15) 131072) (.box (-167) (-13) 131072) (.box (-165) (-15) 131072) (.box (-165) (-13) 131072)) (.box (-83) (-5) 65536) (.split (.box (-163) (-15) 131072) (.box (-163) (-13) 131072) (.box (-161) (-15) 131072) (.box (-161) (-13) 131072)) (.split (.box (-163) (-11) 131072) (.box (-163) (-9) 131072) (.box (-161) (-11) 131072) (.box (-161) (-9) 131072))),by decide +kernel⟩

private theorem part3n221 : Verified (leaf row3 359600 550000 960700) (-41) (-1) 32768 :=
  ⟨(.split (.box (-83) (-3) 65536) (.box (-83) (-1) 65536) (.split (.box (-163) (-7) 131072) (.box (-163) (-5) 131072) (.box (-161) (-7) 131072) (.box (-161) (-5) 131072)) (.box (-81) (-1) 65536)),by decide +kernel⟩

private theorem part3n217 : Verified (leaf row3 359600 550000 960700) (-21) (-1) 16384 :=
  branch (-21) (-1) 16384 part3n218 part3n219 part3n220 part3n221

private theorem part3n209 : Verified (leaf row3 359600 550000 960700) (-11) (-1) 8192 :=
  branch (-11) (-1) 8192 part3n210 part3n211 part3n212 part3n217

private theorem part3n222 : Verified (leaf row3 359600 550000 960700) (-9) (-3) 8192 :=
  ⟨(.split (.box (-19) (-7) 16384) (.split (.box (-39) (-11) 32768) (.box (-39) (-9) 32768) (.box (-37) (-11) 32768) (.box (-37) (-9) 32768)) (.box (-17) (-7) 16384) (.box (-17) (-5) 16384)),by decide +kernel⟩

private theorem part3n224 : Verified (leaf row3 359600 550000 960700) (-19) (-3) 16384 :=
  ⟨(.split (.split (.box (-79) (-15) 65536) (.box (-79) (-13) 65536) (.box (-77) (-15) 65536) (.box (-77) (-13) 65536)) (.split (.box (-79) (-11) 65536) (.split (.box (-159) (-19) 131072) (.box (-159) (-17) 131072) (.box (-157) (-19) 131072) (.box (-157) (-17) 131072)) (.box (-77) (-11) 65536) (.box (-77) (-9) 65536)) (.box (-37) (-7) 32768) (.box (-37) (-5) 32768)),by decide +kernel⟩

private theorem part3n226 : Verified (leaf row3 359600 550000 960700) (-39) (-3) 32768 :=
  ⟨(.split (.split (.box (-159) (-15) 131072) (.box (-159) (-13) 131072) (.box (-157) (-15) 131072) (.box (-157) (-13) 131072)) (.split (.box (-159) (-11) 131072) (.box (-159) (-9) 131072) (.box (-157) (-11) 131072) (.box (-157) (-9) 131072)) (.box (-77) (-7) 65536) (.split (.box (-155) (-11) 131072) (.box (-155) (-9) 131072) (.box (-153) (-11) 131072) (.box (-153) (-9) 131072))),by decide +kernel⟩

private theorem part3n228 : Verified (leaf row3 359600 550000 960700) (-79) (-3) 65536 :=
  ⟨(.split (.box (-159) (-7) 131072) (.box (-159) (-5) 131072) (.box (-157) (-7) 131072) (.box (-157) (-5) 131072)),by decide +kernel⟩

private theorem part3n229 : Verified (leaf row3 359600 550000 960700) (-79) (-1) 65536 :=
  ⟨(.split (.box (-159) (-3) 131072) (.box (-159) (-1) 131072) (.box (-157) (-3) 131072) (.box (-157) (-1) 131072)),by decide +kernel⟩

private theorem part3n230 : Verified (leaf row3 359600 550000 960700) (-77) (-3) 65536 :=
  ⟨(.split (.box (-155) (-7) 131072) (.box (-155) (-5) 131072) (.box (-153) (-7) 131072) (.box (-153) (-5) 131072)),by decide +kernel⟩

private theorem part3n231 : Verified (leaf row3 359600 550000 960700) (-77) (-1) 65536 :=
  ⟨(.split (.box (-155) (-3) 131072) (.box (-155) (-1) 131072) (.box (-153) (-3) 131072) (.box (-153) (-1) 131072)),by decide +kernel⟩

private theorem part3n227 : Verified (leaf row3 359600 550000 960700) (-39) (-1) 32768 :=
  branch (-39) (-1) 32768 part3n228 part3n229 part3n230 part3n231

private theorem part3n232 : Verified (leaf row3 359600 550000 960700) (-37) (-3) 32768 :=
  ⟨(.split (.box (-75) (-7) 65536) (.box (-75) (-5) 65536) (.box (-73) (-7) 65536) (.box (-73) (-5) 65536)),by decide +kernel⟩

private theorem part3n233 : Verified (leaf row3 359600 550000 960700) (-37) (-1) 32768 :=
  ⟨(.split (.box (-75) (-3) 65536) (.split (.box (-151) (-3) 131072) (.box (-151) (-1) 131072) (.box (-149) (-3) 131072) (.box (-149) (-1) 131072)) (.box (-73) (-3) 65536) (.box (-73) (-1) 65536)),by decide +kernel⟩

private theorem part3n225 : Verified (leaf row3 359600 550000 960700) (-19) (-1) 16384 :=
  branch (-19) (-1) 16384 part3n226 part3n227 part3n232 part3n233

private theorem part3n234 : Verified (leaf row3 359600 550000 960700) (-17) (-3) 16384 :=
  ⟨(.box (-17) (-3) 16384),by decide +kernel⟩

private theorem part3n235 : Verified (leaf row3 359600 550000 960700) (-17) (-1) 16384 :=
  ⟨(.split (.box (-35) (-3) 32768) (.box (-35) (-1) 32768) (.box (-33) (-3) 32768) (.box (-33) (-1) 32768)),by decide +kernel⟩

private theorem part3n223 : Verified (leaf row3 359600 550000 960700) (-9) (-1) 8192 :=
  branch (-9) (-1) 8192 part3n224 part3n225 part3n234 part3n235

private theorem part3n203 : Verified (leaf row3 359600 550000 960700) (-5) (-1) 4096 :=
  branch (-5) (-1) 4096 part3n204 part3n209 part3n222 part3n223

private theorem part3n199 : Verified (leaf row3 359600 550000 960700) (-3) (-1) 2048 :=
  branch (-3) (-1) 2048 part3n200 part3n201 part3n202 part3n203

private theorem part3n236 : Verified (leaf row3 359600 550000 960700) (-1) (-3) 2048 :=
  ⟨(.split (.box (-3) (-7) 4096) (.box (-3) (-5) 4096) (.box (-1) (-7) 4096) (.box (-1) (-5) 4096)),by decide +kernel⟩

private theorem part3n237 : Verified (leaf row3 359600 550000 960700) (-1) (-1) 2048 :=
  ⟨(.split (.split (.box (-7) (-7) 8192) (.box (-7) (-5) 8192) (.box (-5) (-7) 8192) (.box (-5) (-5) 8192)) (.split (.box (-7) (-3) 8192) (.split (.box (-15) (-3) 16384) (.box (-15) (-1) 16384) (.box (-13) (-3) 16384) (.box (-13) (-1) 16384)) (.box (-5) (-3) 8192) (.box (-5) (-1) 8192)) (.box (-1) (-3) 4096) (.box (-1) (-1) 4096)),by decide +kernel⟩

private theorem part3n197 : Verified (leaf row3 359600 550000 960700) (-1) (-1) 1024 :=
  branch (-1) (-1) 1024 part3n198 part3n199 part3n236 part3n237

private theorem part3n189 : Verified (leaf row3 359600 550000 960700) (-1) (-1) 512 :=
  branch (-1) (-1) 512 part3n190 part3n191 part3n196 part3n197

private theorem part3n185 : Verified (leaf row3 359600 550000 960700) (-1) (-1) 256 :=
  branch (-1) (-1) 256 part3n186 part3n187 part3n188 part3n189

private theorem part3n181 : Verified (leaf row3 359600 550000 960700) (-1) (-1) 128 :=
  branch (-1) (-1) 128 part3n182 part3n183 part3n184 part3n185

private theorem part3n173 : Verified (leaf row3 359600 550000 960700) (-1) (-1) 64 :=
  branch (-1) (-1) 64 part3n174 part3n175 part3n180 part3n181

private theorem part3n165 : Verified (leaf row3 359600 550000 960700) (-1) (-1) 32 :=
  branch (-1) (-1) 32 part3n166 part3n167 part3n172 part3n173

private theorem part3n25 : Verified (leaf row3 359600 550000 960700) (-1) (-1) 16 :=
  branch (-1) (-1) 16 part3n26 part3n35 part3n164 part3n165

private theorem part3n9 : Verified (leaf row3 359600 550000 960700) (-1) (-1) 8 :=
  branch (-1) (-1) 8 part3n10 part3n15 part3n24 part3n25

private theorem part3n5 : Verified (leaf row3 359600 550000 960700) (-1) (-1) 4 :=
  branch (-1) (-1) 4 part3n6 part3n7 part3n8 part3n9

private theorem part3n1 : Verified (leaf row3 359600 550000 960700) (-1) (-1) 2 :=
  branch (-1) (-1) 2 part3n2 part3n3 part3n4 part3n5

private theorem part3n239 : Verified (leaf row3 359600 550000 960700) (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem part3n240 : Verified (leaf row3 359600 550000 960700) (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem part3n242 : Verified (leaf row3 359600 550000 960700) (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.split (.box (-19) 1 64) (.box (-19) 3 64) (.box (-17) 1 64) (.box (-17) 3 64)) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem part3n243 : Verified (leaf row3 359600 550000 960700) (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem part3n246 : Verified (leaf row3 359600 550000 960700) (-7) 1 32 :=
  ⟨(.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.box (-13) 3 64)),by decide +kernel⟩

private theorem part3n247 : Verified (leaf row3 359600 550000 960700) (-7) 3 32 :=
  ⟨(.split (.box (-15) 5 64) (.box (-15) 7 64) (.box (-13) 5 64) (.box (-13) 7 64)),by decide +kernel⟩

private theorem part3n248 : Verified (leaf row3 359600 550000 960700) (-5) 1 32 :=
  ⟨(.split (.box (-11) 1 64) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.split (.box (-19) 5 128) (.box (-19) 7 128) (.box (-17) 5 128) (.box (-17) 7 128))),by decide +kernel⟩

private theorem part3n249 : Verified (leaf row3 359600 550000 960700) (-5) 3 32 :=
  ⟨(.split (.box (-11) 5 64) (.box (-11) 7 64) (.split (.box (-19) 9 128) (.box (-19) 11 128) (.box (-17) 9 128) (.box (-17) 11 128)) (.split (.box (-19) 13 128) (.box (-19) 15 128) (.box (-17) 13 128) (.box (-17) 15 128))),by decide +kernel⟩

private theorem part3n245 : Verified (leaf row3 359600 550000 960700) (-3) 1 16 :=
  branch (-3) 1 16 part3n246 part3n247 part3n248 part3n249

private theorem part3n250 : Verified (leaf row3 359600 550000 960700) (-3) 3 16 :=
  ⟨(.split (.box (-7) 5 32) (.box (-7) 7 32) (.split (.box (-11) 9 64) (.box (-11) 11 64) (.box (-9) 9 64) (.box (-9) 11 64)) (.box (-5) 7 32)),by decide +kernel⟩

private theorem part3n253 : Verified (leaf row3 359600 550000 960700) (-7) 1 64 :=
  ⟨(.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)),by decide +kernel⟩

private theorem part3n254 : Verified (leaf row3 359600 550000 960700) (-7) 3 64 :=
  ⟨(.split (.box (-15) 5 128) (.box (-15) 7 128) (.box (-13) 5 128) (.box (-13) 7 128)),by decide +kernel⟩

private theorem part3n256 : Verified (leaf row3 359600 550000 960700) (-11) 1 128 :=
  ⟨(.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)),by decide +kernel⟩

private theorem part3n257 : Verified (leaf row3 359600 550000 960700) (-11) 3 128 :=
  ⟨(.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)),by decide +kernel⟩

private theorem part3n258 : Verified (leaf row3 359600 550000 960700) (-9) 1 128 :=
  ⟨(.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)),by decide +kernel⟩

private theorem part3n259 : Verified (leaf row3 359600 550000 960700) (-9) 3 128 :=
  ⟨(.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256)),by decide +kernel⟩

private theorem part3n255 : Verified (leaf row3 359600 550000 960700) (-5) 1 64 :=
  branch (-5) 1 64 part3n256 part3n257 part3n258 part3n259

private theorem part3n260 : Verified (leaf row3 359600 550000 960700) (-5) 3 64 :=
  ⟨(.split (.box (-11) 5 128) (.box (-11) 7 128) (.split (.box (-19) 9 256) (.box (-19) 11 256) (.box (-17) 9 256) (.box (-17) 11 256)) (.split (.box (-19) 13 256) (.box (-19) 15 256) (.box (-17) 13 256) (.box (-17) 15 256))),by decide +kernel⟩

private theorem part3n252 : Verified (leaf row3 359600 550000 960700) (-3) 1 32 :=
  branch (-3) 1 32 part3n253 part3n254 part3n255 part3n260

private theorem part3n262 : Verified (leaf row3 359600 550000 960700) (-7) 5 64 :=
  ⟨(.split (.box (-15) 9 128) (.box (-15) 11 128) (.box (-13) 9 128) (.box (-13) 11 128)),by decide +kernel⟩

private theorem part3n263 : Verified (leaf row3 359600 550000 960700) (-7) 7 64 :=
  ⟨(.split (.box (-15) 13 128) (.box (-15) 15 128) (.box (-13) 13 128) (.box (-13) 15 128)),by decide +kernel⟩

private theorem part3n264 : Verified (leaf row3 359600 550000 960700) (-5) 5 64 :=
  ⟨(.split (.box (-11) 9 128) (.box (-11) 11 128) (.box (-9) 9 128) (.box (-9) 11 128)),by decide +kernel⟩

private theorem part3n265 : Verified (leaf row3 359600 550000 960700) (-5) 7 64 :=
  ⟨(.split (.box (-11) 13 128) (.box (-11) 15 128) (.box (-9) 13 128) (.box (-9) 15 128)),by decide +kernel⟩

private theorem part3n261 : Verified (leaf row3 359600 550000 960700) (-3) 3 32 :=
  branch (-3) 3 32 part3n262 part3n263 part3n264 part3n265

private theorem part3n268 : Verified (leaf row3 359600 550000 960700) (-7) 1 128 :=
  ⟨(.split (.box (-15) 1 256) (.box (-15) 3 256) (.split (.box (-27) 1 512) (.box (-27) 3 512) (.box (-25) 1 512) (.box (-25) 3 512)) (.box (-13) 3 256)),by decide +kernel⟩

private theorem part3n269 : Verified (leaf row3 359600 550000 960700) (-7) 3 128 :=
  ⟨(.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)),by decide +kernel⟩

private theorem part3n271 : Verified (leaf row3 359600 550000 960700) (-11) 1 256 :=
  ⟨(.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)),by decide +kernel⟩

private theorem part3n272 : Verified (leaf row3 359600 550000 960700) (-11) 3 256 :=
  ⟨(.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)),by decide +kernel⟩

private theorem part3n273 : Verified (leaf row3 359600 550000 960700) (-9) 1 256 :=
  ⟨(.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.split (.box (-35) 5 1024) (.box (-35) 7 1024) (.box (-33) 5 1024) (.box (-33) 7 1024))),by decide +kernel⟩

private theorem part3n274 : Verified (leaf row3 359600 550000 960700) (-9) 3 256 :=
  ⟨(.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512)),by decide +kernel⟩

private theorem part3n270 : Verified (leaf row3 359600 550000 960700) (-5) 1 128 :=
  branch (-5) 1 128 part3n271 part3n272 part3n273 part3n274

private theorem part3n275 : Verified (leaf row3 359600 550000 960700) (-5) 3 128 :=
  ⟨(.split (.split (.box (-23) 9 512) (.box (-23) 11 512) (.box (-21) 9 512) (.box (-21) 11 512)) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.box (-9) 7 256)),by decide +kernel⟩

private theorem part3n267 : Verified (leaf row3 359600 550000 960700) (-3) 1 64 :=
  branch (-3) 1 64 part3n268 part3n269 part3n270 part3n275

private theorem part3n277 : Verified (leaf row3 359600 550000 960700) (-7) 5 128 :=
  ⟨(.split (.box (-15) 9 256) (.box (-15) 11 256) (.box (-13) 9 256) (.box (-13) 11 256)),by decide +kernel⟩

private theorem part3n278 : Verified (leaf row3 359600 550000 960700) (-7) 7 128 :=
  ⟨(.split (.box (-15) 13 256) (.box (-15) 15 256) (.box (-13) 13 256) (.box (-13) 15 256)),by decide +kernel⟩

private theorem part3n279 : Verified (leaf row3 359600 550000 960700) (-5) 5 128 :=
  ⟨(.split (.box (-11) 9 256) (.box (-11) 11 256) (.box (-9) 9 256) (.box (-9) 11 256)),by decide +kernel⟩

private theorem part3n280 : Verified (leaf row3 359600 550000 960700) (-5) 7 128 :=
  ⟨(.split (.box (-11) 13 256) (.box (-11) 15 256) (.box (-9) 13 256) (.box (-9) 15 256)),by decide +kernel⟩

private theorem part3n276 : Verified (leaf row3 359600 550000 960700) (-3) 3 64 :=
  branch (-3) 3 64 part3n277 part3n278 part3n279 part3n280

private theorem part3n284 : Verified (leaf row3 359600 550000 960700) (-15) 1 512 :=
  ⟨(.split (.box (-31) 1 1024) (.box (-31) 3 1024) (.box (-29) 1 1024) (.box (-29) 3 1024)),by decide +kernel⟩

private theorem part3n285 : Verified (leaf row3 359600 550000 960700) (-15) 3 512 :=
  ⟨(.split (.box (-31) 5 1024) (.box (-31) 7 1024) (.box (-29) 5 1024) (.box (-29) 7 1024)),by decide +kernel⟩

private theorem part3n286 : Verified (leaf row3 359600 550000 960700) (-13) 1 512 :=
  ⟨(.split (.box (-27) 1 1024) (.split (.box (-55) 5 2048) (.box (-55) 7 2048) (.box (-53) 5 2048) (.box (-53) 7 2048)) (.box (-25) 1 1024) (.split (.box (-51) 5 2048) (.box (-51) 7 2048) (.box (-49) 5 2048) (.split (.box (-99) 13 4096) (.box (-99) 15 4096) (.box (-97) 13 4096) (.box (-97) 15 4096)))),by decide +kernel⟩

private theorem part3n288 : Verified (leaf row3 359600 550000 960700) (-27) 5 1024 :=
  ⟨(.split (.box (-55) 9 2048) (.box (-55) 11 2048) (.box (-53) 9 2048) (.box (-53) 11 2048)),by decide +kernel⟩

private theorem part3n289 : Verified (leaf row3 359600 550000 960700) (-27) 7 1024 :=
  ⟨(.box (-27) 7 1024),by decide +kernel⟩

private theorem part3n290 : Verified (leaf row3 359600 550000 960700) (-25) 5 1024 :=
  ⟨(.split (.box (-51) 9 2048) (.box (-51) 11 2048) (.split (.box (-99) 17 4096) (.box (-99) 19 4096) (.box (-97) 17 4096) (.box (-97) 19 4096)) (.split (.box (-99) 21 4096) (.box (-99) 23 4096) (.box (-97) 21 4096) (.box (-97) 23 4096))),by decide +kernel⟩

private theorem part3n291 : Verified (leaf row3 359600 550000 960700) (-25) 7 1024 :=
  ⟨(.split (.box (-51) 13 2048) (.box (-51) 15 2048) (.box (-49) 13 2048) (.box (-49) 15 2048)),by decide +kernel⟩

private theorem part3n287 : Verified (leaf row3 359600 550000 960700) (-13) 3 512 :=
  branch (-13) 3 512 part3n288 part3n289 part3n290 part3n291

private theorem part3n283 : Verified (leaf row3 359600 550000 960700) (-7) 1 256 :=
  branch (-7) 1 256 part3n284 part3n285 part3n286 part3n287

private theorem part3n292 : Verified (leaf row3 359600 550000 960700) (-7) 3 256 :=
  ⟨(.split (.split (.box (-31) 9 1024) (.box (-31) 11 1024) (.box (-29) 9 1024) (.box (-29) 11 1024)) (.box (-15) 7 512) (.split (.box (-27) 9 1024) (.box (-27) 11 1024) (.box (-25) 9 1024) (.box (-25) 11 1024)) (.box (-13) 7 512)),by decide +kernel⟩

private theorem part3n295 : Verified (leaf row3 359600 550000 960700) (-23) 1 1024 :=
  ⟨(.box (-23) 1 1024),by decide +kernel⟩

private theorem part3n297 : Verified (leaf row3 359600 550000 960700) (-47) 5 2048 :=
  ⟨(.box (-47) 5 2048),by decide +kernel⟩

private theorem part3n298 : Verified (leaf row3 359600 550000 960700) (-47) 7 2048 :=
  ⟨(.split (.box (-95) 13 4096) (.box (-95) 15 4096) (.box (-93) 13 4096) (.split (.box (-187) 29 8192) (.box (-187) 31 8192) (.box (-185) 29 8192) (.box (-185) 31 8192))),by decide +kernel⟩

private theorem part3n299 : Verified (leaf row3 359600 550000 960700) (-45) 5 2048 :=
  ⟨(.box (-45) 5 2048),by decide +kernel⟩

private theorem part3n300 : Verified (leaf row3 359600 550000 960700) (-45) 7 2048 :=
  ⟨(.split (.box (-91) 13 4096) (.split (.box (-183) 29 8192) (.box (-183) 31 8192) (.box (-181) 29 8192) (.box (-181) 31 8192)) (.box (-89) 13 4096) (.box (-89) 15 4096)),by decide +kernel⟩

private theorem part3n296 : Verified (leaf row3 359600 550000 960700) (-23) 3 1024 :=
  branch (-23) 3 1024 part3n297 part3n298 part3n299 part3n300

private theorem part3n301 : Verified (leaf row3 359600 550000 960700) (-21) 1 1024 :=
  ⟨(.box (-21) 1 1024),by decide +kernel⟩

private theorem part3n302 : Verified (leaf row3 359600 550000 960700) (-21) 3 1024 :=
  ⟨(.split (.box (-43) 5 2048) (.split (.box (-87) 13 4096) (.box (-87) 15 4096) (.box (-85) 13 4096) (.box (-85) 15 4096)) (.box (-41) 5 2048) (.box (-41) 7 2048)),by decide +kernel⟩

private theorem part3n294 : Verified (leaf row3 359600 550000 960700) (-11) 1 512 :=
  branch (-11) 1 512 part3n295 part3n296 part3n301 part3n302

private theorem part3n306 : Verified (leaf row3 359600 550000 960700) (-95) 17 4096 :=
  ⟨(.split (.box (-191) 33 8192) (.box (-191) 35 8192) (.box (-189) 33 8192) (.split (.box (-379) 69 16384) (.box (-379) 71 16384) (.box (-377) 69 16384) (.box (-377) 71 16384))),by decide +kernel⟩

private theorem part3n307 : Verified (leaf row3 359600 550000 960700) (-95) 19 4096 :=
  ⟨(.split (.box (-191) 37 8192) (.box (-191) 39 8192) (.split (.box (-379) 73 16384) (.box (-379) 75 16384) (.box (-377) 73 16384) (.box (-377) 75 16384)) (.box (-189) 39 8192)),by decide +kernel⟩

private theorem part3n309 : Verified (leaf row3 359600 550000 960700) (-187) 33 8192 :=
  ⟨(.split (.box (-375) 65 16384) (.box (-375) 67 16384) (.box (-373) 65 16384) (.box (-373) 67 16384)),by decide +kernel⟩

private theorem part3n310 : Verified (leaf row3 359600 550000 960700) (-187) 35 8192 :=
  ⟨(.split (.box (-375) 69 16384) (.box (-375) 71 16384) (.split (.box (-747) 137 32768) (.box (-747) 139 32768) (.box (-745) 137 32768) (.split (.box (-1491) 277 65536) (.box (-1491) 279 65536) (.box (-1489) 277 65536) (.box (-1489) 279 65536))) (.split (.box (-747) 141 32768) (.box (-747) 143 32768) (.box (-745) 141 32768) (.box (-745) 143 32768))),by decide +kernel⟩

private theorem part3n311 : Verified (leaf row3 359600 550000 960700) (-185) 33 8192 :=
  ⟨(.split (.box (-371) 65 16384) (.box (-371) 67 16384) (.box (-369) 65 16384) (.box (-369) 67 16384)),by decide +kernel⟩

private theorem part3n314 : Verified (leaf row3 359600 550000 960700) (-743) 137 32768 :=
  ⟨(.box (-743) 137 32768),by decide +kernel⟩

private theorem part3n315 : Verified (leaf row3 359600 550000 960700) (-743) 139 32768 :=
  ⟨(.split (.box (-1487) 277 65536) (.box (-1487) 279 65536) (.box (-1485) 277 65536) (.split (.box (-2971) 557 131072) (.box (-2971) 559 131072) (.box (-2969) 557 131072) (.box (-2969) 559 131072))),by decide +kernel⟩

private theorem part3n316 : Verified (leaf row3 359600 550000 960700) (-741) 137 32768 :=
  ⟨(.box (-741) 137 32768),by decide +kernel⟩

private theorem part3n318 : Verified (leaf row3 359600 550000 960700) (-1483) 277 65536 :=
  ⟨(.box (-1483) 277 65536),by decide +kernel⟩

private theorem part3n319 : Verified (leaf row3 359600 550000 960700) (-1483) 279 65536 :=
  ⟨(.split (.box (-2967) 557 131072) (.box (-2967) 559 131072) (.box (-2965) 557 131072) (.split (.box (-5931) 1117 262144) (.box (-5931) 1119 262144) (.box (-5929) 1117 262144) (.box (-5929) 1119 262144))),by decide +kernel⟩

private theorem part3n320 : Verified (leaf row3 359600 550000 960700) (-1481) 277 65536 :=
  ⟨(.box (-1481) 277 65536),by decide +kernel⟩

private theorem part3n321 : Verified (leaf row3 359600 550000 960700) (-1481) 279 65536 :=
  ⟨(.split (.box (-2963) 557 131072) (.split (.box (-5927) 1117 262144) (.box (-5927) 1119 262144) (.box (-5925) 1117 262144) (.box (-5925) 1119 262144)) (.box (-2961) 557 131072) (.box (-2961) 559 131072)),by decide +kernel⟩

private theorem part3n317 : Verified (leaf row3 359600 550000 960700) (-741) 139 32768 :=
  branch (-741) 139 32768 part3n318 part3n319 part3n320 part3n321

private theorem part3n313 : Verified (leaf row3 359600 550000 960700) (-371) 69 16384 :=
  branch (-371) 69 16384 part3n314 part3n315 part3n316 part3n317

private theorem part3n323 : Verified (leaf row3 359600 550000 960700) (-743) 141 32768 :=
  ⟨(.split (.box (-1487) 281 65536) (.box (-1487) 283 65536) (.split (.box (-2971) 561 131072) (.box (-2971) 563 131072) (.box (-2969) 561 131072) (.box (-2969) 563 131072)) (.box (-1485) 283 65536)),by decide +kernel⟩

private theorem part3n324 : Verified (leaf row3 359600 550000 960700) (-743) 143 32768 :=
  ⟨(.box (-743) 143 32768),by decide +kernel⟩

private theorem part3n326 : Verified (leaf row3 359600 550000 960700) (-1483) 281 65536 :=
  ⟨(.split (.box (-2967) 561 131072) (.box (-2967) 563 131072) (.split (.box (-5931) 1121 262144) (.box (-5931) 1123 262144) (.box (-5929) 1121 262144) (.box (-5929) 1123 262144)) (.box (-2965) 563 131072)),by decide +kernel⟩

private theorem part3n327 : Verified (leaf row3 359600 550000 960700) (-1483) 283 65536 :=
  ⟨(.box (-1483) 283 65536),by decide +kernel⟩

private theorem part3n328 : Verified (leaf row3 359600 550000 960700) (-1481) 281 65536 :=
  ⟨(.split (.split (.box (-5927) 1121 262144) (.box (-5927) 1123 262144) (.box (-5925) 1121 262144) (.box (-5925) 1123 262144)) (.box (-2963) 563 131072) (.split (.box (-5923) 1121 262144) (.box (-5923) 1123 262144) (.box (-5921) 1121 262144) (.box (-5921) 1123 262144)) (.box (-2961) 563 131072)),by decide +kernel⟩

private theorem part3n329 : Verified (leaf row3 359600 550000 960700) (-1481) 283 65536 :=
  ⟨(.box (-1481) 283 65536),by decide +kernel⟩

private theorem part3n325 : Verified (leaf row3 359600 550000 960700) (-741) 141 32768 :=
  branch (-741) 141 32768 part3n326 part3n327 part3n328 part3n329

private theorem part3n330 : Verified (leaf row3 359600 550000 960700) (-741) 143 32768 :=
  ⟨(.box (-741) 143 32768),by decide +kernel⟩

private theorem part3n322 : Verified (leaf row3 359600 550000 960700) (-371) 71 16384 :=
  branch (-371) 71 16384 part3n323 part3n324 part3n325 part3n330

private theorem part3n331 : Verified (leaf row3 359600 550000 960700) (-369) 69 16384 :=
  ⟨(.split (.box (-739) 137 32768) (.split (.box (-1479) 277 65536) (.split (.box (-2959) 557 131072) (.box (-2959) 559 131072) (.box (-2957) 557 131072) (.box (-2957) 559 131072)) (.box (-1477) 277 65536) (.box (-1477) 279 65536)) (.box (-737) 137 32768) (.box (-737) 139 32768)),by decide +kernel⟩

private theorem part3n332 : Verified (leaf row3 359600 550000 960700) (-369) 71 16384 :=
  ⟨(.split (.split (.split (.box (-2959) 561 131072) (.box (-2959) 563 131072) (.box (-2957) 561 131072) (.box (-2957) 563 131072)) (.box (-1479) 283 65536) (.box (-1477) 281 65536) (.box (-1477) 283 65536)) (.box (-739) 143 32768) (.split (.box (-1475) 281 65536) (.box (-1475) 283 65536) (.box (-1473) 281 65536) (.box (-1473) 283 65536)) (.box (-737) 143 32768)),by decide +kernel⟩

private theorem part3n312 : Verified (leaf row3 359600 550000 960700) (-185) 35 8192 :=
  branch (-185) 35 8192 part3n313 part3n322 part3n331 part3n332

private theorem part3n308 : Verified (leaf row3 359600 550000 960700) (-93) 17 4096 :=
  branch (-93) 17 4096 part3n309 part3n310 part3n311 part3n312

private theorem part3n333 : Verified (leaf row3 359600 550000 960700) (-93) 19 4096 :=
  ⟨(.split (.split (.box (-375) 73 16384) (.box (-375) 75 16384) (.box (-373) 73 16384) (.box (-373) 75 16384)) (.box (-187) 39 8192) (.split (.box (-371) 73 16384) (.box (-371) 75 16384) (.box (-369) 73 16384) (.box (-369) 75 16384)) (.box (-185) 39 8192)),by decide +kernel⟩

private theorem part3n305 : Verified (leaf row3 359600 550000 960700) (-47) 9 2048 :=
  branch (-47) 9 2048 part3n306 part3n307 part3n308 part3n333

private theorem part3n334 : Verified (leaf row3 359600 550000 960700) (-47) 11 2048 :=
  ⟨(.split (.box (-95) 21 4096) (.box (-95) 23 4096) (.box (-93) 21 4096) (.box (-93) 23 4096)),by decide +kernel⟩

private theorem part3n337 : Verified (leaf row3 359600 550000 960700) (-183) 33 8192 :=
  ⟨(.split (.box (-367) 65 16384) (.box (-367) 67 16384) (.box (-365) 65 16384) (.box (-365) 67 16384)),by decide +kernel⟩

private theorem part3n338 : Verified (leaf row3 359600 550000 960700) (-183) 35 8192 :=
  ⟨(.split (.split (.box (-735) 137 32768) (.box (-735) 139 32768) (.box (-733) 137 32768) (.box (-733) 139 32768)) (.split (.box (-735) 141 32768) (.box (-735) 143 32768) (.box (-733) 141 32768) (.box (-733) 143 32768)) (.box (-365) 69 16384) (.box (-365) 71 16384)),by decide +kernel⟩

private theorem part3n339 : Verified (leaf row3 359600 550000 960700) (-181) 33 8192 :=
  ⟨(.box (-181) 33 8192),by decide +kernel⟩

private theorem part3n340 : Verified (leaf row3 359600 550000 960700) (-181) 35 8192 :=
  ⟨(.split (.box (-363) 69 16384) (.box (-363) 71 16384) (.box (-361) 69 16384) (.box (-361) 71 16384)),by decide +kernel⟩

private theorem part3n336 : Verified (leaf row3 359600 550000 960700) (-91) 17 4096 :=
  branch (-91) 17 4096 part3n337 part3n338 part3n339 part3n340

private theorem part3n341 : Verified (leaf row3 359600 550000 960700) (-91) 19 4096 :=
  ⟨(.split (.split (.box (-367) 73 16384) (.box (-367) 75 16384) (.box (-365) 73 16384) (.box (-365) 75 16384)) (.box (-183) 39 8192) (.box (-181) 37 8192) (.box (-181) 39 8192)),by decide +kernel⟩

private theorem part3n342 : Verified (leaf row3 359600 550000 960700) (-89) 17 4096 :=
  ⟨(.split (.box (-179) 33 8192) (.box (-179) 35 8192) (.box (-177) 33 8192) (.box (-177) 35 8192)),by decide +kernel⟩

private theorem part3n343 : Verified (leaf row3 359600 550000 960700) (-89) 19 4096 :=
  ⟨(.split (.box (-179) 37 8192) (.box (-179) 39 8192) (.box (-177) 37 8192) (.box (-177) 39 8192)),by decide +kernel⟩

private theorem part3n335 : Verified (leaf row3 359600 550000 960700) (-45) 9 2048 :=
  branch (-45) 9 2048 part3n336 part3n341 part3n342 part3n343

private theorem part3n344 : Verified (leaf row3 359600 550000 960700) (-45) 11 2048 :=
  ⟨(.split (.box (-91) 21 4096) (.box (-91) 23 4096) (.box (-89) 21 4096) (.box (-89) 23 4096)),by decide +kernel⟩

private theorem part3n304 : Verified (leaf row3 359600 550000 960700) (-23) 5 1024 :=
  branch (-23) 5 1024 part3n305 part3n334 part3n335 part3n344

private theorem part3n345 : Verified (leaf row3 359600 550000 960700) (-23) 7 1024 :=
  ⟨(.split (.box (-47) 13 2048) (.box (-47) 15 2048) (.box (-45) 13 2048) (.box (-45) 15 2048)),by decide +kernel⟩

private theorem part3n346 : Verified (leaf row3 359600 550000 960700) (-21) 5 1024 :=
  ⟨(.split (.split (.box (-87) 17 4096) (.box (-87) 19 4096) (.box (-85) 17 4096) (.box (-85) 19 4096)) (.box (-43) 11 2048) (.box (-41) 9 2048) (.box (-41) 11 2048)),by decide +kernel⟩

private theorem part3n347 : Verified (leaf row3 359600 550000 960700) (-21) 7 1024 :=
  ⟨(.box (-21) 7 1024),by decide +kernel⟩

private theorem part3n303 : Verified (leaf row3 359600 550000 960700) (-11) 3 512 :=
  branch (-11) 3 512 part3n304 part3n345 part3n346 part3n347

private theorem part3n348 : Verified (leaf row3 359600 550000 960700) (-9) 1 512 :=
  ⟨(.split (.box (-19) 1 1024) (.box (-19) 3 1024) (.box (-17) 1 1024) (.box (-17) 3 1024)),by decide +kernel⟩

private theorem part3n349 : Verified (leaf row3 359600 550000 960700) (-9) 3 512 :=
  ⟨(.split (.split (.box (-39) 9 2048) (.box (-39) 11 2048) (.box (-37) 9 2048) (.box (-37) 11 2048)) (.box (-19) 7 1024) (.box (-17) 5 1024) (.box (-17) 7 1024)),by decide +kernel⟩

private theorem part3n293 : Verified (leaf row3 359600 550000 960700) (-5) 1 256 :=
  branch (-5) 1 256 part3n294 part3n303 part3n348 part3n349

private theorem part3n350 : Verified (leaf row3 359600 550000 960700) (-5) 3 256 :=
  ⟨(.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512)),by decide +kernel⟩

private theorem part3n282 : Verified (leaf row3 359600 550000 960700) (-3) 1 128 :=
  branch (-3) 1 128 part3n283 part3n292 part3n293 part3n350

private theorem part3n351 : Verified (leaf row3 359600 550000 960700) (-3) 3 128 :=
  ⟨(.split (.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.box (-7) 7 256) (.box (-5) 5 256) (.box (-5) 7 256)),by decide +kernel⟩

private theorem part3n353 : Verified (leaf row3 359600 550000 960700) (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.split (.box (-15) 5 1024) (.box (-15) 7 1024) (.box (-13) 5 1024) (.box (-13) 7 1024)) (.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)) (.box (-5) 3 512)),by decide +kernel⟩

private theorem part3n354 : Verified (leaf row3 359600 550000 960700) (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem part3n356 : Verified (leaf row3 359600 550000 960700) (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem part3n357 : Verified (leaf row3 359600 550000 960700) (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem part3n359 : Verified (leaf row3 359600 550000 960700) (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem part3n360 : Verified (leaf row3 359600 550000 960700) (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem part3n363 : Verified (leaf row3 359600 550000 960700) (-7) 1 4096 :=
  ⟨(.split (.box (-15) 1 8192) (.box (-15) 3 8192) (.box (-13) 1 8192) (.box (-13) 3 8192)),by decide +kernel⟩

private theorem part3n364 : Verified (leaf row3 359600 550000 960700) (-7) 3 4096 :=
  ⟨(.box (-7) 3 4096),by decide +kernel⟩

private theorem part3n366 : Verified (leaf row3 359600 550000 960700) (-11) 1 8192 :=
  ⟨(.split (.box (-23) 1 16384) (.box (-23) 3 16384) (.split (.box (-43) 1 32768) (.box (-43) 3 32768) (.split (.box (-83) 1 65536) (.box (-83) 3 65536) (.box (-81) 1 65536) (.box (-81) 3 65536)) (.box (-41) 3 32768)) (.split (.box (-43) 5 32768) (.box (-43) 7 32768) (.box (-41) 5 32768) (.box (-41) 7 32768))),by decide +kernel⟩

private theorem part3n367 : Verified (leaf row3 359600 550000 960700) (-11) 3 8192 :=
  ⟨(.split (.box (-23) 5 16384) (.box (-23) 7 16384) (.box (-21) 5 16384) (.box (-21) 7 16384)),by decide +kernel⟩

private theorem part3n370 : Verified (leaf row3 359600 550000 960700) (-39) 1 32768 :=
  ⟨(.split (.box (-79) 1 65536) (.box (-79) 3 65536) (.split (.box (-155) 1 131072) (.box (-155) 3 131072) (.box (-153) 1 131072) (.box (-153) 3 131072)) (.box (-77) 3 65536)),by decide +kernel⟩

private theorem part3n371 : Verified (leaf row3 359600 550000 960700) (-39) 3 32768 :=
  ⟨(.split (.box (-79) 5 65536) (.box (-79) 7 65536) (.box (-77) 5 65536) (.box (-77) 7 65536)),by decide +kernel⟩

private theorem part3n372 : Verified (leaf row3 359600 550000 960700) (-37) 1 32768 :=
  ⟨(.split (.box (-75) 1 65536) (.box (-75) 3 65536) (.box (-73) 1 65536) (.box (-73) 3 65536)),by decide +kernel⟩

private theorem part3n373 : Verified (leaf row3 359600 550000 960700) (-37) 3 32768 :=
  ⟨(.split (.box (-75) 5 65536) (.box (-75) 7 65536) (.box (-73) 5 65536) (.box (-73) 7 65536)),by decide +kernel⟩

private theorem part3n369 : Verified (leaf row3 359600 550000 960700) (-19) 1 16384 :=
  branch (-19) 1 16384 part3n370 part3n371 part3n372 part3n373

private theorem part3n374 : Verified (leaf row3 359600 550000 960700) (-19) 3 16384 :=
  ⟨(.split (.box (-39) 5 32768) (.box (-39) 7 32768) (.split (.box (-75) 9 65536) (.box (-75) 11 65536) (.box (-73) 9 65536) (.box (-73) 11 65536)) (.box (-37) 7 32768)),by decide +kernel⟩

private theorem part3n375 : Verified (leaf row3 359600 550000 960700) (-17) 1 16384 :=
  ⟨(.split (.split (.box (-71) 1 65536) (.box (-71) 3 65536) (.box (-69) 1 65536) (.box (-69) 3 65536)) (.split (.box (-71) 5 65536) (.box (-71) 7 65536) (.box (-69) 5 65536) (.box (-69) 7 65536)) (.box (-33) 1 32768) (.box (-33) 3 32768)),by decide +kernel⟩

private theorem part3n376 : Verified (leaf row3 359600 550000 960700) (-17) 3 16384 :=
  ⟨(.split (.box (-35) 5 32768) (.split (.box (-71) 13 65536) (.box (-71) 15 65536) (.box (-69) 13 65536) (.box (-69) 15 65536)) (.split (.box (-67) 9 65536) (.box (-67) 11 65536) (.box (-65) 9 65536) (.box (-65) 11 65536)) (.box (-33) 7 32768)),by decide +kernel⟩

private theorem part3n368 : Verified (leaf row3 359600 550000 960700) (-9) 1 8192 :=
  branch (-9) 1 8192 part3n369 part3n374 part3n375 part3n376

private theorem part3n377 : Verified (leaf row3 359600 550000 960700) (-9) 3 8192 :=
  ⟨(.split (.split (.box (-39) 9 32768) (.box (-39) 11 32768) (.box (-37) 9 32768) (.box (-37) 11 32768)) (.box (-19) 7 16384) (.split (.box (-35) 9 32768) (.box (-35) 11 32768) (.box (-33) 9 32768) (.box (-33) 11 32768)) (.split (.box (-35) 13 32768) (.box (-35) 15 32768) (.box (-33) 13 32768) (.box (-33) 15 32768))),by decide +kernel⟩

private theorem part3n365 : Verified (leaf row3 359600 550000 960700) (-5) 1 4096 :=
  branch (-5) 1 4096 part3n366 part3n367 part3n368 part3n377

private theorem part3n378 : Verified (leaf row3 359600 550000 960700) (-5) 3 4096 :=
  ⟨(.split (.box (-11) 5 8192) (.box (-11) 7 8192) (.split (.box (-19) 9 16384) (.box (-19) 11 16384) (.box (-17) 9 16384) (.box (-17) 11 16384)) (.split (.box (-19) 13 16384) (.box (-19) 15 16384) (.box (-17) 13 16384) (.box (-17) 15 16384))),by decide +kernel⟩

private theorem part3n362 : Verified (leaf row3 359600 550000 960700) (-3) 1 2048 :=
  branch (-3) 1 2048 part3n363 part3n364 part3n365 part3n378

private theorem part3n379 : Verified (leaf row3 359600 550000 960700) (-3) 3 2048 :=
  ⟨(.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.split (.box (-11) 9 8192) (.box (-11) 11 8192) (.box (-9) 9 8192) (.box (-9) 11 8192)) (.box (-5) 7 4096)),by decide +kernel⟩

private theorem part3n382 : Verified (leaf row3 359600 550000 960700) (-7) 1 8192 :=
  ⟨(.split (.split (.box (-31) 1 32768) (.box (-31) 3 32768) (.box (-29) 1 32768) (.box (-29) 3 32768)) (.split (.box (-31) 5 32768) (.box (-31) 7 32768) (.box (-29) 5 32768) (.box (-29) 7 32768)) (.box (-13) 1 16384) (.box (-13) 3 16384)),by decide +kernel⟩

private theorem part3n384 : Verified (leaf row3 359600 550000 960700) (-15) 5 16384 :=
  ⟨(.split (.box (-31) 9 32768) (.box (-31) 11 32768) (.box (-29) 9 32768) (.box (-29) 11 32768)),by decide +kernel⟩

private theorem part3n385 : Verified (leaf row3 359600 550000 960700) (-15) 7 16384 :=
  ⟨(.split (.box (-31) 13 32768) (.box (-31) 15 32768) (.box (-29) 13 32768) (.box (-29) 15 32768)),by decide +kernel⟩

private theorem part3n386 : Verified (leaf row3 359600 550000 960700) (-13) 5 16384 :=
  ⟨(.split (.box (-27) 9 32768) (.box (-27) 11 32768) (.box (-25) 9 32768) (.box (-25) 11 32768)),by decide +kernel⟩

private theorem part3n387 : Verified (leaf row3 359600 550000 960700) (-13) 7 16384 :=
  ⟨(.split (.box (-27) 13 32768) (.box (-27) 15 32768) (.box (-25) 13 32768) (.box (-25) 15 32768)),by decide +kernel⟩

private theorem part3n383 : Verified (leaf row3 359600 550000 960700) (-7) 3 8192 :=
  branch (-7) 3 8192 part3n384 part3n385 part3n386 part3n387

private theorem part3n388 : Verified (leaf row3 359600 550000 960700) (-5) 1 8192 :=
  ⟨(.box (-5) 1 8192),by decide +kernel⟩

private theorem part3n389 : Verified (leaf row3 359600 550000 960700) (-5) 3 8192 :=
  ⟨(.split (.box (-11) 5 16384) (.box (-11) 7 16384) (.box (-9) 5 16384) (.box (-9) 7 16384)),by decide +kernel⟩

private theorem part3n381 : Verified (leaf row3 359600 550000 960700) (-3) 1 4096 :=
  branch (-3) 1 4096 part3n382 part3n383 part3n388 part3n389

private theorem part3n391 : Verified (leaf row3 359600 550000 960700) (-7) 5 8192 :=
  ⟨(.split (.split (.box (-31) 17 32768) (.box (-31) 19 32768) (.box (-29) 17 32768) (.box (-29) 19 32768)) (.split (.box (-31) 21 32768) (.box (-31) 23 32768) (.box (-29) 21 32768) (.box (-29) 23 32768)) (.split (.box (-27) 17 32768) (.box (-27) 19 32768) (.box (-25) 17 32768) (.box (-25) 19 32768)) (.box (-13) 11 16384)),by decide +kernel⟩

private theorem part3n392 : Verified (leaf row3 359600 550000 960700) (-7) 7 8192 :=
  ⟨(.split (.box (-15) 13 16384) (.box (-15) 15 16384) (.split (.box (-27) 25 32768) (.box (-27) 27 32768) (.box (-25) 25 32768) (.box (-25) 27 32768)) (.split (.box (-27) 29 32768) (.box (-27) 31 32768) (.box (-25) 29 32768) (.box (-25) 31 32768))),by decide +kernel⟩

private theorem part3n393 : Verified (leaf row3 359600 550000 960700) (-5) 5 8192 :=
  ⟨(.split (.box (-11) 9 16384) (.split (.box (-23) 21 32768) (.box (-23) 23 32768) (.box (-21) 21 32768) (.box (-21) 23 32768)) (.box (-9) 9 16384) (.box (-9) 11 16384)),by decide +kernel⟩

private theorem part3n394 : Verified (leaf row3 359600 550000 960700) (-5) 7 8192 :=
  ⟨(.split (.split (.box (-23) 25 32768) (.box (-23) 27 32768) (.box (-21) 25 32768) (.box (-21) 27 32768)) (.box (-11) 15 16384) (.box (-9) 13 16384) (.split (.box (-19) 29 32768) (.box (-19) 31 32768) (.box (-17) 29 32768) (.box (-17) 31 32768))),by decide +kernel⟩

private theorem part3n390 : Verified (leaf row3 359600 550000 960700) (-3) 3 4096 :=
  branch (-3) 3 4096 part3n391 part3n392 part3n393 part3n394

private theorem part3n395 : Verified (leaf row3 359600 550000 960700) (-1) 1 4096 :=
  ⟨(.split (.box (-3) 1 8192) (.box (-3) 3 8192) (.box (-1) 1 8192) (.box (-1) 3 8192)),by decide +kernel⟩

private theorem part3n396 : Verified (leaf row3 359600 550000 960700) (-1) 3 4096 :=
  ⟨(.split (.box (-3) 5 8192) (.split (.box (-7) 13 16384) (.box (-7) 15 16384) (.box (-5) 13 16384) (.box (-5) 15 16384)) (.box (-1) 5 8192) (.box (-1) 7 8192)),by decide +kernel⟩

private theorem part3n380 : Verified (leaf row3 359600 550000 960700) (-1) 1 2048 :=
  branch (-1) 1 2048 part3n381 part3n390 part3n395 part3n396

private theorem part3n399 : Verified (leaf row3 359600 550000 960700) (-7) 9 8192 :=
  ⟨(.split (.box (-15) 17 16384) (.box (-15) 19 16384) (.box (-13) 17 16384) (.box (-13) 19 16384)),by decide +kernel⟩

private theorem part3n400 : Verified (leaf row3 359600 550000 960700) (-7) 11 8192 :=
  ⟨(.box (-7) 11 8192),by decide +kernel⟩

private theorem part3n402 : Verified (leaf row3 359600 550000 960700) (-11) 17 16384 :=
  ⟨(.split (.box (-23) 33 32768) (.box (-23) 35 32768) (.box (-21) 33 32768) (.box (-21) 35 32768)),by decide +kernel⟩

private theorem part3n403 : Verified (leaf row3 359600 550000 960700) (-11) 19 16384 :=
  ⟨(.split (.box (-23) 37 32768) (.box (-23) 39 32768) (.box (-21) 37 32768) (.box (-21) 39 32768)),by decide +kernel⟩

private theorem part3n404 : Verified (leaf row3 359600 550000 960700) (-9) 17 16384 :=
  ⟨(.split (.box (-19) 33 32768) (.box (-19) 35 32768) (.box (-17) 33 32768) (.box (-17) 35 32768)),by decide +kernel⟩

private theorem part3n405 : Verified (leaf row3 359600 550000 960700) (-9) 19 16384 :=
  ⟨(.split (.box (-19) 37 32768) (.box (-19) 39 32768) (.box (-17) 37 32768) (.box (-17) 39 32768)),by decide +kernel⟩

private theorem part3n401 : Verified (leaf row3 359600 550000 960700) (-5) 9 8192 :=
  branch (-5) 9 8192 part3n402 part3n403 part3n404 part3n405

private theorem part3n406 : Verified (leaf row3 359600 550000 960700) (-5) 11 8192 :=
  ⟨(.split (.box (-11) 21 16384) (.box (-11) 23 16384) (.split (.box (-19) 41 32768) (.box (-19) 43 32768) (.box (-17) 41 32768) (.box (-17) 43 32768)) (.split (.box (-19) 45 32768) (.box (-19) 47 32768) (.box (-17) 45 32768) (.box (-17) 47 32768))),by decide +kernel⟩

private theorem part3n398 : Verified (leaf row3 359600 550000 960700) (-3) 5 4096 :=
  branch (-3) 5 4096 part3n399 part3n400 part3n401 part3n406

private theorem part3n407 : Verified (leaf row3 359600 550000 960700) (-3) 7 4096 :=
  ⟨(.split (.box (-7) 13 8192) (.box (-7) 15 8192) (.split (.box (-11) 25 16384) (.box (-11) 27 16384) (.box (-9) 25 16384) (.box (-9) 27 16384)) (.split (.box (-11) 29 16384) (.box (-11) 31 16384) (.box (-9) 29 16384) (.box (-9) 31 16384))),by decide +kernel⟩

private theorem part3n409 : Verified (leaf row3 359600 550000 960700) (-3) 9 8192 :=
  ⟨(.split (.split (.box (-15) 33 32768) (.box (-15) 35 32768) (.box (-13) 33 32768) (.box (-13) 35 32768)) (.split (.box (-15) 37 32768) (.box (-15) 39 32768) (.box (-13) 37 32768) (.box (-13) 39 32768)) (.box (-5) 17 16384) (.box (-5) 19 16384)),by decide +kernel⟩

private theorem part3n411 : Verified (leaf row3 359600 550000 960700) (-7) 21 16384 :=
  ⟨(.split (.box (-15) 41 32768) (.box (-15) 43 32768) (.box (-13) 41 32768) (.box (-13) 43 32768)),by decide +kernel⟩

private theorem part3n412 : Verified (leaf row3 359600 550000 960700) (-7) 23 16384 :=
  ⟨(.split (.box (-15) 45 32768) (.box (-15) 47 32768) (.box (-13) 45 32768) (.box (-13) 47 32768)),by decide +kernel⟩

private theorem part3n413 : Verified (leaf row3 359600 550000 960700) (-5) 21 16384 :=
  ⟨(.split (.box (-11) 41 32768) (.box (-11) 43 32768) (.box (-9) 41 32768) (.box (-9) 43 32768)),by decide +kernel⟩

private theorem part3n414 : Verified (leaf row3 359600 550000 960700) (-5) 23 16384 :=
  ⟨(.split (.box (-11) 45 32768) (.box (-11) 47 32768) (.box (-9) 45 32768) (.box (-9) 47 32768)),by decide +kernel⟩

private theorem part3n410 : Verified (leaf row3 359600 550000 960700) (-3) 11 8192 :=
  branch (-3) 11 8192 part3n411 part3n412 part3n413 part3n414

private theorem part3n415 : Verified (leaf row3 359600 550000 960700) (-1) 9 8192 :=
  ⟨(.box (-1) 9 8192),by decide +kernel⟩

private theorem part3n416 : Verified (leaf row3 359600 550000 960700) (-1) 11 8192 :=
  ⟨(.split (.box (-3) 21 16384) (.box (-3) 23 16384) (.box (-1) 21 16384) (.box (-1) 23 16384)),by decide +kernel⟩

private theorem part3n408 : Verified (leaf row3 359600 550000 960700) (-1) 5 4096 :=
  branch (-1) 5 4096 part3n409 part3n410 part3n415 part3n416

private theorem part3n419 : Verified (leaf row3 359600 550000 960700) (-7) 25 16384 :=
  ⟨(.split (.box (-15) 49 32768) (.box (-15) 51 32768) (.box (-13) 49 32768) (.box (-13) 51 32768)),by decide +kernel⟩

private theorem part3n420 : Verified (leaf row3 359600 550000 960700) (-7) 27 16384 :=
  ⟨(.split (.box (-15) 53 32768) (.box (-15) 55 32768) (.box (-13) 53 32768) (.box (-13) 55 32768)),by decide +kernel⟩

private theorem part3n421 : Verified (leaf row3 359600 550000 960700) (-5) 25 16384 :=
  ⟨(.split (.box (-11) 49 32768) (.box (-11) 51 32768) (.box (-9) 49 32768) (.split (.box (-19) 101 65536) (.box (-19) 103 65536) (.box (-17) 101 65536) (.box (-17) 103 65536))),by decide +kernel⟩

private theorem part3n423 : Verified (leaf row3 359600 550000 960700) (-11) 53 32768 :=
  ⟨(.split (.box (-23) 105 65536) (.box (-23) 107 65536) (.box (-21) 105 65536) (.box (-21) 107 65536)),by decide +kernel⟩

private theorem part3n424 : Verified (leaf row3 359600 550000 960700) (-11) 55 32768 :=
  ⟨(.split (.box (-23) 109 65536) (.box (-23) 111 65536) (.box (-21) 109 65536) (.box (-21) 111 65536)),by decide +kernel⟩

private theorem part3n425 : Verified (leaf row3 359600 550000 960700) (-9) 53 32768 :=
  ⟨(.split (.box (-19) 105 65536) (.box (-19) 107 65536) (.box (-17) 105 65536) (.box (-17) 107 65536)),by decide +kernel⟩

private theorem part3n426 : Verified (leaf row3 359600 550000 960700) (-9) 55 32768 :=
  ⟨(.split (.box (-19) 109 65536) (.box (-19) 111 65536) (.box (-17) 109 65536) (.box (-17) 111 65536)),by decide +kernel⟩

private theorem part3n422 : Verified (leaf row3 359600 550000 960700) (-5) 27 16384 :=
  branch (-5) 27 16384 part3n423 part3n424 part3n425 part3n426

private theorem part3n418 : Verified (leaf row3 359600 550000 960700) (-3) 13 8192 :=
  branch (-3) 13 8192 part3n419 part3n420 part3n421 part3n422

private theorem part3n428 : Verified (leaf row3 359600 550000 960700) (-7) 29 16384 :=
  ⟨(.split (.box (-15) 57 32768) (.box (-15) 59 32768) (.box (-13) 57 32768) (.box (-13) 59 32768)),by decide +kernel⟩

private theorem part3n429 : Verified (leaf row3 359600 550000 960700) (-7) 31 16384 :=
  ⟨(.box (-7) 31 16384),by decide +kernel⟩

private theorem part3n430 : Verified (leaf row3 359600 550000 960700) (-5) 29 16384 :=
  ⟨(.split (.split (.box (-23) 113 65536) (.box (-23) 115 65536) (.box (-21) 113 65536) (.box (-21) 115 65536)) (.box (-11) 59 32768) (.split (.box (-19) 113 65536) (.box (-19) 115 65536) (.box (-17) 113 65536) (.box (-17) 115 65536)) (.split (.box (-19) 117 65536) (.box (-19) 119 65536) (.box (-17) 117 65536) (.box (-17) 119 65536))),by decide +kernel⟩

private theorem part3n431 : Verified (leaf row3 359600 550000 960700) (-5) 31 16384 :=
  ⟨(.split (.box (-11) 61 32768) (.box (-11) 63 32768) (.split (.box (-19) 121 65536) (.box (-19) 123 65536) (.box (-17) 121 65536) (.box (-17) 123 65536)) (.split (.box (-19) 125 65536) (.box (-19) 127 65536) (.box (-17) 125 65536) (.box (-17) 127 65536))),by decide +kernel⟩

private theorem part3n427 : Verified (leaf row3 359600 550000 960700) (-3) 15 8192 :=
  branch (-3) 15 8192 part3n428 part3n429 part3n430 part3n431

private theorem part3n432 : Verified (leaf row3 359600 550000 960700) (-1) 13 8192 :=
  ⟨(.split (.split (.box (-7) 49 32768) (.box (-7) 51 32768) (.box (-5) 49 32768) (.box (-5) 51 32768)) (.split (.box (-7) 53 32768) (.split (.box (-15) 109 65536) (.box (-15) 111 65536) (.box (-13) 109 65536) (.box (-13) 111 65536)) (.box (-5) 53 32768) (.box (-5) 55 32768)) (.box (-1) 25 16384) (.box (-1) 27 16384)),by decide +kernel⟩

private theorem part3n435 : Verified (leaf row3 359600 550000 960700) (-7) 57 32768 :=
  ⟨(.split (.box (-15) 113 65536) (.box (-15) 115 65536) (.box (-13) 113 65536) (.box (-13) 115 65536)),by decide +kernel⟩

private theorem part3n436 : Verified (leaf row3 359600 550000 960700) (-7) 59 32768 :=
  ⟨(.split (.box (-15) 117 65536) (.box (-15) 119 65536) (.box (-13) 117 65536) (.split (.box (-27) 237 131072) (.box (-27) 239 131072) (.box (-25) 237 131072) (.box (-25) 239 131072))),by decide +kernel⟩

private theorem part3n437 : Verified (leaf row3 359600 550000 960700) (-5) 57 32768 :=
  ⟨(.box (-5) 57 32768),by decide +kernel⟩

private theorem part3n438 : Verified (leaf row3 359600 550000 960700) (-5) 59 32768 :=
  ⟨(.split (.box (-11) 117 65536) (.box (-11) 119 65536) (.box (-9) 117 65536) (.box (-9) 119 65536)),by decide +kernel⟩

private theorem part3n434 : Verified (leaf row3 359600 550000 960700) (-3) 29 16384 :=
  branch (-3) 29 16384 part3n435 part3n436 part3n437 part3n438

private theorem part3n441 : Verified (leaf row3 359600 550000 960700) (-15) 121 65536 :=
  ⟨(.split (.box (-31) 241 131072) (.box (-31) 243 131072) (.box (-29) 241 131072) (.box (-29) 243 131072)),by decide +kernel⟩

private theorem part3n442 : Verified (leaf row3 359600 550000 960700) (-15) 123 65536 :=
  ⟨(.split (.box (-31) 245 131072) (.box (-31) 247 131072) (.box (-29) 245 131072) (.box (-29) 247 131072)),by decide +kernel⟩

private theorem part3n443 : Verified (leaf row3 359600 550000 960700) (-13) 121 65536 :=
  ⟨(.split (.box (-27) 241 131072) (.box (-27) 243 131072) (.box (-25) 241 131072) (.box (-25) 243 131072)),by decide +kernel⟩

private theorem part3n444 : Verified (leaf row3 359600 550000 960700) (-13) 123 65536 :=
  ⟨(.split (.box (-27) 245 131072) (.box (-27) 247 131072) (.box (-25) 245 131072) (.box (-25) 247 131072)),by decide +kernel⟩

private theorem part3n440 : Verified (leaf row3 359600 550000 960700) (-7) 61 32768 :=
  branch (-7) 61 32768 part3n441 part3n442 part3n443 part3n444

private theorem part3n445 : Verified (leaf row3 359600 550000 960700) (-7) 63 32768 :=
  ⟨(.split (.split (.box (-31) 249 131072) (.box (-31) 251 131072) (.box (-29) 249 131072) (.box (-29) 251 131072)) (.box (-15) 127 65536) (.split (.box (-27) 249 131072) (.box (-27) 251 131072) (.box (-25) 249 131072) (.box (-25) 251 131072)) (.split (.box (-27) 253 131072) (.box (-27) 255 131072) (.box (-25) 253 131072) (.box (-25) 255 131072))),by decide +kernel⟩

private theorem part3n446 : Verified (leaf row3 359600 550000 960700) (-5) 61 32768 :=
  ⟨(.split (.split (.box (-23) 241 131072) (.box (-23) 243 131072) (.box (-21) 241 131072) (.box (-21) 243 131072)) (.split (.box (-23) 245 131072) (.box (-23) 247 131072) (.box (-21) 245 131072) (.box (-21) 247 131072)) (.box (-9) 121 65536) (.box (-9) 123 65536)),by decide +kernel⟩

private theorem part3n448 : Verified (leaf row3 359600 550000 960700) (-11) 125 65536 :=
  ⟨(.split (.box (-23) 249 131072) (.box (-23) 251 131072) (.box (-21) 249 131072) (.box (-21) 251 131072)),by decide +kernel⟩

private theorem part3n449 : Verified (leaf row3 359600 550000 960700) (-11) 127 65536 :=
  ⟨(.split (.box (-23) 253 131072) (.box (-23) 255 131072) (.box (-21) 253 131072) (.split (.box (-43) 509 262144) (.box (-43) 511 262144) (.box (-41) 509 262144) (.box (-41) 511 262144))),by decide +kernel⟩

private theorem part3n450 : Verified (leaf row3 359600 550000 960700) (-9) 125 65536 :=
  ⟨(.box (-9) 125 65536),by decide +kernel⟩

private theorem part3n451 : Verified (leaf row3 359600 550000 960700) (-9) 127 65536 :=
  ⟨(.split (.box (-19) 253 131072) (.box (-19) 255 131072) (.box (-17) 253 131072) (.box (-17) 255 131072)),by decide +kernel⟩

private theorem part3n447 : Verified (leaf row3 359600 550000 960700) (-5) 63 32768 :=
  branch (-5) 63 32768 part3n448 part3n449 part3n450 part3n451

private theorem part3n439 : Verified (leaf row3 359600 550000 960700) (-3) 31 16384 :=
  branch (-3) 31 16384 part3n440 part3n445 part3n446 part3n447

private theorem part3n452 : Verified (leaf row3 359600 550000 960700) (-1) 29 16384 :=
  ⟨(.split (.box (-3) 57 32768) (.box (-3) 59 32768) (.box (-1) 57 32768) (.box (-1) 59 32768)),by decide +kernel⟩

private theorem part3n453 : Verified (leaf row3 359600 550000 960700) (-1) 31 16384 :=
  ⟨(.split (.box (-3) 61 32768) (.split (.box (-7) 125 65536) (.box (-7) 127 65536) (.box (-5) 125 65536) (.box (-5) 127 65536)) (.box (-1) 61 32768) (.box (-1) 63 32768)),by decide +kernel⟩

private theorem part3n433 : Verified (leaf row3 359600 550000 960700) (-1) 15 8192 :=
  branch (-1) 15 8192 part3n434 part3n439 part3n452 part3n453

private theorem part3n417 : Verified (leaf row3 359600 550000 960700) (-1) 7 4096 :=
  branch (-1) 7 4096 part3n418 part3n427 part3n432 part3n433

private theorem part3n397 : Verified (leaf row3 359600 550000 960700) (-1) 3 2048 :=
  branch (-1) 3 2048 part3n398 part3n407 part3n408 part3n417

private theorem part3n361 : Verified (leaf row3 359600 550000 960700) (-1) 1 1024 :=
  branch (-1) 1 1024 part3n362 part3n379 part3n380 part3n397

private theorem part3n455 : Verified (leaf row3 359600 550000 960700) (-3) 5 2048 :=
  ⟨(.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)),by decide +kernel⟩

private theorem part3n456 : Verified (leaf row3 359600 550000 960700) (-3) 7 2048 :=
  ⟨(.box (-3) 7 2048),by decide +kernel⟩

private theorem part3n458 : Verified (leaf row3 359600 550000 960700) (-3) 9 4096 :=
  ⟨(.split (.box (-7) 17 8192) (.box (-7) 19 8192) (.box (-5) 17 8192) (.box (-5) 19 8192)),by decide +kernel⟩

private theorem part3n459 : Verified (leaf row3 359600 550000 960700) (-3) 11 4096 :=
  ⟨(.box (-3) 11 4096),by decide +kernel⟩

private theorem part3n461 : Verified (leaf row3 359600 550000 960700) (-3) 17 8192 :=
  ⟨(.split (.box (-7) 33 16384) (.box (-7) 35 16384) (.split (.box (-11) 65 32768) (.box (-11) 67 32768) (.box (-9) 65 32768) (.box (-9) 67 32768)) (.box (-5) 35 16384)),by decide +kernel⟩

private theorem part3n462 : Verified (leaf row3 359600 550000 960700) (-3) 19 8192 :=
  ⟨(.split (.box (-7) 37 16384) (.box (-7) 39 16384) (.box (-5) 37 16384) (.box (-5) 39 16384)),by decide +kernel⟩

private theorem part3n465 : Verified (leaf row3 359600 550000 960700) (-7) 65 32768 :=
  ⟨(.split (.box (-15) 129 65536) (.box (-15) 131 65536) (.split (.box (-27) 257 131072) (.box (-27) 259 131072) (.box (-25) 257 131072) (.box (-25) 259 131072)) (.box (-13) 131 65536)),by decide +kernel⟩

private theorem part3n466 : Verified (leaf row3 359600 550000 960700) (-7) 67 32768 :=
  ⟨(.split (.box (-15) 133 65536) (.box (-15) 135 65536) (.box (-13) 133 65536) (.box (-13) 135 65536)),by decide +kernel⟩

private theorem part3n468 : Verified (leaf row3 359600 550000 960700) (-11) 129 65536 :=
  ⟨(.split (.split (.box (-47) 513 262144) (.box (-47) 515 262144) (.box (-45) 513 262144) (.box (-45) 515 262144)) (.box (-23) 259 131072) (.box (-21) 257 131072) (.box (-21) 259 131072)),by decide +kernel⟩

private theorem part3n469 : Verified (leaf row3 359600 550000 960700) (-11) 131 65536 :=
  ⟨(.split (.box (-23) 261 131072) (.box (-23) 263 131072) (.box (-21) 261 131072) (.box (-21) 263 131072)),by decide +kernel⟩

private theorem part3n470 : Verified (leaf row3 359600 550000 960700) (-9) 129 65536 :=
  ⟨(.split (.box (-19) 257 131072) (.box (-19) 259 131072) (.box (-17) 257 131072) (.box (-17) 259 131072)),by decide +kernel⟩

private theorem part3n471 : Verified (leaf row3 359600 550000 960700) (-9) 131 65536 :=
  ⟨(.split (.box (-19) 261 131072) (.box (-19) 263 131072) (.box (-17) 261 131072) (.box (-17) 263 131072)),by decide +kernel⟩

private theorem part3n467 : Verified (leaf row3 359600 550000 960700) (-5) 65 32768 :=
  branch (-5) 65 32768 part3n468 part3n469 part3n470 part3n471

private theorem part3n473 : Verified (leaf row3 359600 550000 960700) (-11) 133 65536 :=
  ⟨(.split (.box (-23) 265 131072) (.box (-23) 267 131072) (.box (-21) 265 131072) (.box (-21) 267 131072)),by decide +kernel⟩

private theorem part3n474 : Verified (leaf row3 359600 550000 960700) (-11) 135 65536 :=
  ⟨(.split (.box (-23) 269 131072) (.box (-23) 271 131072) (.box (-21) 269 131072) (.box (-21) 271 131072)),by decide +kernel⟩

private theorem part3n475 : Verified (leaf row3 359600 550000 960700) (-9) 133 65536 :=
  ⟨(.split (.box (-19) 265 131072) (.box (-19) 267 131072) (.box (-17) 265 131072) (.box (-17) 267 131072)),by decide +kernel⟩

private theorem part3n476 : Verified (leaf row3 359600 550000 960700) (-9) 135 65536 :=
  ⟨(.split (.box (-19) 269 131072) (.box (-19) 271 131072) (.box (-17) 269 131072) (.box (-17) 271 131072)),by decide +kernel⟩

private theorem part3n472 : Verified (leaf row3 359600 550000 960700) (-5) 67 32768 :=
  branch (-5) 67 32768 part3n473 part3n474 part3n475 part3n476

private theorem part3n464 : Verified (leaf row3 359600 550000 960700) (-3) 33 16384 :=
  branch (-3) 33 16384 part3n465 part3n466 part3n467 part3n472

private theorem part3n477 : Verified (leaf row3 359600 550000 960700) (-3) 35 16384 :=
  ⟨(.split (.box (-7) 69 32768) (.box (-7) 71 32768) (.split (.box (-11) 137 65536) (.box (-11) 139 65536) (.split (.box (-19) 273 131072) (.box (-19) 275 131072) (.box (-17) 273 131072) (.box (-17) 275 131072)) (.box (-9) 139 65536)) (.split (.box (-11) 141 65536) (.box (-11) 143 65536) (.box (-9) 141 65536) (.box (-9) 143 65536))),by decide +kernel⟩

private theorem part3n479 : Verified (leaf row3 359600 550000 960700) (-3) 65 32768 :=
  ⟨(.split (.box (-7) 129 65536) (.split (.box (-15) 261 131072) (.box (-15) 263 131072) (.box (-13) 261 131072) (.box (-13) 263 131072)) (.box (-5) 129 65536) (.box (-5) 131 65536)),by decide +kernel⟩

private theorem part3n480 : Verified (leaf row3 359600 550000 960700) (-3) 67 32768 :=
  ⟨(.split (.split (.box (-15) 265 131072) (.box (-15) 267 131072) (.box (-13) 265 131072) (.box (-13) 267 131072)) (.split (.box (-15) 269 131072) (.box (-15) 271 131072) (.box (-13) 269 131072) (.box (-13) 271 131072)) (.box (-5) 133 65536) (.box (-5) 135 65536)),by decide +kernel⟩

private theorem part3n481 : Verified (leaf row3 359600 550000 960700) (-1) 65 32768 :=
  ⟨(.box (-1) 65 32768),by decide +kernel⟩

private theorem part3n482 : Verified (leaf row3 359600 550000 960700) (-1) 67 32768 :=
  ⟨(.box (-1) 67 32768),by decide +kernel⟩

private theorem part3n478 : Verified (leaf row3 359600 550000 960700) (-1) 33 16384 :=
  branch (-1) 33 16384 part3n479 part3n480 part3n481 part3n482

private theorem part3n484 : Verified (leaf row3 359600 550000 960700) (-3) 69 32768 :=
  ⟨(.split (.box (-7) 137 65536) (.box (-7) 139 65536) (.box (-5) 137 65536) (.box (-5) 139 65536)),by decide +kernel⟩

private theorem part3n485 : Verified (leaf row3 359600 550000 960700) (-3) 71 32768 :=
  ⟨(.split (.box (-7) 141 65536) (.box (-7) 143 65536) (.box (-5) 141 65536) (.box (-5) 143 65536)),by decide +kernel⟩

private theorem part3n486 : Verified (leaf row3 359600 550000 960700) (-1) 69 32768 :=
  ⟨(.split (.box (-3) 137 65536) (.box (-3) 139 65536) (.box (-1) 137 65536) (.box (-1) 139 65536)),by decide +kernel⟩

private theorem part3n487 : Verified (leaf row3 359600 550000 960700) (-1) 71 32768 :=
  ⟨(.split (.box (-3) 141 65536) (.box (-3) 143 65536) (.box (-1) 141 65536) (.box (-1) 143 65536)),by decide +kernel⟩

private theorem part3n483 : Verified (leaf row3 359600 550000 960700) (-1) 35 16384 :=
  branch (-1) 35 16384 part3n484 part3n485 part3n486 part3n487

private theorem part3n463 : Verified (leaf row3 359600 550000 960700) (-1) 17 8192 :=
  branch (-1) 17 8192 part3n464 part3n477 part3n478 part3n483

private theorem part3n489 : Verified (leaf row3 359600 550000 960700) (-3) 37 16384 :=
  ⟨(.split (.box (-7) 73 32768) (.box (-7) 75 32768) (.box (-5) 73 32768) (.box (-5) 75 32768)),by decide +kernel⟩

private theorem part3n490 : Verified (leaf row3 359600 550000 960700) (-3) 39 16384 :=
  ⟨(.split (.box (-7) 77 32768) (.box (-7) 79 32768) (.box (-5) 77 32768) (.box (-5) 79 32768)),by decide +kernel⟩

private theorem part3n491 : Verified (leaf row3 359600 550000 960700) (-1) 37 16384 :=
  ⟨(.split (.split (.box (-7) 145 65536) (.box (-7) 147 65536) (.box (-5) 145 65536) (.box (-5) 147 65536)) (.split (.box (-7) 149 65536) (.box (-7) 151 65536) (.box (-5) 149 65536) (.box (-5) 151 65536)) (.split (.box (-3) 145 65536) (.box (-3) 147 65536) (.box (-1) 145 65536) (.box (-1) 147 65536)) (.box (-1) 75 32768)),by decide +kernel⟩

private theorem part3n492 : Verified (leaf row3 359600 550000 960700) (-1) 39 16384 :=
  ⟨(.split (.box (-3) 77 32768) (.box (-3) 79 32768) (.box (-1) 77 32768) (.box (-1) 79 32768)),by decide +kernel⟩

private theorem part3n488 : Verified (leaf row3 359600 550000 960700) (-1) 19 8192 :=
  branch (-1) 19 8192 part3n489 part3n490 part3n491 part3n492

private theorem part3n460 : Verified (leaf row3 359600 550000 960700) (-1) 9 4096 :=
  branch (-1) 9 4096 part3n461 part3n462 part3n463 part3n488

private theorem part3n493 : Verified (leaf row3 359600 550000 960700) (-1) 11 4096 :=
  ⟨(.split (.box (-3) 21 8192) (.box (-3) 23 8192) (.split (.box (-3) 41 16384) (.box (-3) 43 16384) (.split (.box (-3) 81 32768) (.box (-3) 83 32768) (.box (-1) 81 32768) (.box (-1) 83 32768)) (.box (-1) 43 16384)) (.split (.box (-3) 45 16384) (.box (-3) 47 16384) (.box (-1) 45 16384) (.box (-1) 47 16384))),by decide +kernel⟩

private theorem part3n457 : Verified (leaf row3 359600 550000 960700) (-1) 5 2048 :=
  branch (-1) 5 2048 part3n458 part3n459 part3n460 part3n493

private theorem part3n494 : Verified (leaf row3 359600 550000 960700) (-1) 7 2048 :=
  ⟨(.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.split (.box (-3) 25 8192) (.box (-3) 27 8192) (.box (-1) 25 8192) (.box (-1) 27 8192)) (.split (.box (-3) 29 8192) (.box (-3) 31 8192) (.box (-1) 29 8192) (.box (-1) 31 8192))),by decide +kernel⟩

private theorem part3n454 : Verified (leaf row3 359600 550000 960700) (-1) 3 1024 :=
  branch (-1) 3 1024 part3n455 part3n456 part3n457 part3n494

private theorem part3n358 : Verified (leaf row3 359600 550000 960700) (-1) 1 512 :=
  branch (-1) 1 512 part3n359 part3n360 part3n361 part3n454

private theorem part3n495 : Verified (leaf row3 359600 550000 960700) (-1) 3 512 :=
  ⟨(.split (.box (-3) 5 1024) (.box (-3) 7 1024) (.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.box (-1) 11 2048)) (.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048))),by decide +kernel⟩

private theorem part3n355 : Verified (leaf row3 359600 550000 960700) (-1) 1 256 :=
  branch (-1) 1 256 part3n356 part3n357 part3n358 part3n495

private theorem part3n496 : Verified (leaf row3 359600 550000 960700) (-1) 3 256 :=
  ⟨(.split (.box (-3) 5 512) (.box (-3) 7 512) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.box (-1) 9 1024) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem part3n352 : Verified (leaf row3 359600 550000 960700) (-1) 1 128 :=
  branch (-1) 1 128 part3n353 part3n354 part3n355 part3n496

private theorem part3n498 : Verified (leaf row3 359600 550000 960700) (-3) 5 256 :=
  ⟨(.box (-3) 5 256),by decide +kernel⟩

private theorem part3n499 : Verified (leaf row3 359600 550000 960700) (-3) 7 256 :=
  ⟨(.box (-3) 7 256),by decide +kernel⟩

private theorem part3n500 : Verified (leaf row3 359600 550000 960700) (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.box (-1) 21 1024) (.box (-1) 23 1024))),by decide +kernel⟩

private theorem part3n501 : Verified (leaf row3 359600 550000 960700) (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem part3n497 : Verified (leaf row3 359600 550000 960700) (-1) 3 128 :=
  branch (-1) 3 128 part3n498 part3n499 part3n500 part3n501

private theorem part3n281 : Verified (leaf row3 359600 550000 960700) (-1) 1 64 :=
  branch (-1) 1 64 part3n282 part3n351 part3n352 part3n497

private theorem part3n503 : Verified (leaf row3 359600 550000 960700) (-3) 5 128 :=
  ⟨(.split (.box (-7) 9 256) (.box (-7) 11 256) (.box (-5) 9 256) (.box (-5) 11 256)),by decide +kernel⟩

private theorem part3n504 : Verified (leaf row3 359600 550000 960700) (-3) 7 128 :=
  ⟨(.split (.box (-7) 13 256) (.box (-7) 15 256) (.box (-5) 13 256) (.box (-5) 15 256)),by decide +kernel⟩

private theorem part3n505 : Verified (leaf row3 359600 550000 960700) (-1) 5 128 :=
  ⟨(.split (.box (-3) 9 256) (.box (-3) 11 256) (.split (.box (-3) 17 512) (.box (-3) 19 512) (.split (.box (-3) 33 1024) (.box (-3) 35 1024) (.box (-1) 33 1024) (.box (-1) 35 1024)) (.box (-1) 19 512)) (.split (.box (-3) 21 512) (.box (-3) 23 512) (.box (-1) 21 512) (.box (-1) 23 512))),by decide +kernel⟩

private theorem part3n506 : Verified (leaf row3 359600 550000 960700) (-1) 7 128 :=
  ⟨(.split (.box (-3) 13 256) (.box (-3) 15 256) (.split (.box (-3) 25 512) (.box (-3) 27 512) (.box (-1) 25 512) (.box (-1) 27 512)) (.split (.box (-3) 29 512) (.box (-3) 31 512) (.box (-1) 29 512) (.box (-1) 31 512))),by decide +kernel⟩

private theorem part3n502 : Verified (leaf row3 359600 550000 960700) (-1) 3 64 :=
  branch (-1) 3 64 part3n503 part3n504 part3n505 part3n506

private theorem part3n266 : Verified (leaf row3 359600 550000 960700) (-1) 1 32 :=
  branch (-1) 1 32 part3n267 part3n276 part3n281 part3n502

private theorem part3n508 : Verified (leaf row3 359600 550000 960700) (-3) 5 64 :=
  ⟨(.split (.box (-7) 9 128) (.box (-7) 11 128) (.split (.box (-11) 17 256) (.box (-11) 19 256) (.box (-9) 17 256) (.box (-9) 19 256)) (.box (-5) 11 128)),by decide +kernel⟩

private theorem part3n509 : Verified (leaf row3 359600 550000 960700) (-3) 7 64 :=
  ⟨(.split (.box (-7) 13 128) (.box (-7) 15 128) (.box (-5) 13 128) (.box (-5) 15 128)),by decide +kernel⟩

private theorem part3n511 : Verified (leaf row3 359600 550000 960700) (-3) 9 128 :=
  ⟨(.split (.box (-7) 17 256) (.box (-7) 19 256) (.box (-5) 17 256) (.box (-5) 19 256)),by decide +kernel⟩

private theorem part3n512 : Verified (leaf row3 359600 550000 960700) (-3) 11 128 :=
  ⟨(.split (.box (-7) 21 256) (.box (-7) 23 256) (.box (-5) 21 256) (.box (-5) 23 256)),by decide +kernel⟩

private theorem part3n513 : Verified (leaf row3 359600 550000 960700) (-1) 9 128 :=
  ⟨(.split (.box (-3) 17 256) (.split (.box (-7) 37 512) (.box (-7) 39 512) (.box (-5) 37 512) (.box (-5) 39 512)) (.split (.box (-3) 33 512) (.box (-3) 35 512) (.box (-1) 33 512) (.box (-1) 35 512)) (.split (.box (-3) 37 512) (.box (-3) 39 512) (.box (-1) 37 512) (.box (-1) 39 512))),by decide +kernel⟩

private theorem part3n514 : Verified (leaf row3 359600 550000 960700) (-1) 11 128 :=
  ⟨(.split (.split (.box (-7) 41 512) (.box (-7) 43 512) (.box (-5) 41 512) (.box (-5) 43 512)) (.split (.box (-7) 45 512) (.box (-7) 47 512) (.box (-5) 45 512) (.box (-5) 47 512)) (.box (-1) 21 256) (.box (-1) 23 256)),by decide +kernel⟩

private theorem part3n510 : Verified (leaf row3 359600 550000 960700) (-1) 5 64 :=
  branch (-1) 5 64 part3n511 part3n512 part3n513 part3n514

private theorem part3n516 : Verified (leaf row3 359600 550000 960700) (-3) 13 128 :=
  ⟨(.split (.box (-7) 25 256) (.box (-7) 27 256) (.box (-5) 25 256) (.box (-5) 27 256)),by decide +kernel⟩

private theorem part3n517 : Verified (leaf row3 359600 550000 960700) (-3) 15 128 :=
  ⟨(.split (.box (-7) 29 256) (.box (-7) 31 256) (.split (.box (-11) 57 512) (.box (-11) 59 512) (.box (-9) 57 512) (.box (-9) 59 512)) (.split (.box (-11) 61 512) (.box (-11) 63 512) (.box (-9) 61 512) (.box (-9) 63 512))),by decide +kernel⟩

private theorem part3n518 : Verified (leaf row3 359600 550000 960700) (-1) 13 128 :=
  ⟨(.split (.split (.box (-7) 49 512) (.box (-7) 51 512) (.box (-5) 49 512) (.box (-5) 51 512)) (.box (-3) 27 256) (.box (-1) 25 256) (.box (-1) 27 256)),by decide +kernel⟩

private theorem part3n519 : Verified (leaf row3 359600 550000 960700) (-1) 15 128 :=
  ⟨(.split (.box (-3) 29 256) (.box (-3) 31 256) (.box (-1) 29 256) (.box (-1) 31 256)),by decide +kernel⟩

private theorem part3n515 : Verified (leaf row3 359600 550000 960700) (-1) 7 64 :=
  branch (-1) 7 64 part3n516 part3n517 part3n518 part3n519

private theorem part3n507 : Verified (leaf row3 359600 550000 960700) (-1) 3 32 :=
  branch (-1) 3 32 part3n508 part3n509 part3n510 part3n515

private theorem part3n251 : Verified (leaf row3 359600 550000 960700) (-1) 1 16 :=
  branch (-1) 1 16 part3n252 part3n261 part3n266 part3n507

private theorem part3n521 : Verified (leaf row3 359600 550000 960700) (-3) 5 32 :=
  ⟨(.split (.box (-7) 9 64) (.box (-7) 11 64) (.split (.box (-11) 17 128) (.box (-11) 19 128) (.box (-9) 17 128) (.box (-9) 19 128)) (.box (-5) 11 64)),by decide +kernel⟩

private theorem part3n522 : Verified (leaf row3 359600 550000 960700) (-3) 7 32 :=
  ⟨(.split (.box (-7) 13 64) (.box (-7) 15 64) (.box (-5) 13 64) (.split (.box (-11) 29 128) (.box (-11) 31 128) (.box (-9) 29 128) (.box (-9) 31 128))),by decide +kernel⟩

private theorem part3n524 : Verified (leaf row3 359600 550000 960700) (-3) 9 64 :=
  ⟨(.split (.box (-7) 17 128) (.box (-7) 19 128) (.box (-5) 17 128) (.box (-5) 19 128)),by decide +kernel⟩

private theorem part3n526 : Verified (leaf row3 359600 550000 960700) (-7) 21 128 :=
  ⟨(.box (-7) 21 128),by decide +kernel⟩

private theorem part3n527 : Verified (leaf row3 359600 550000 960700) (-7) 23 128 :=
  ⟨(.box (-7) 23 128),by decide +kernel⟩

private theorem part3n528 : Verified (leaf row3 359600 550000 960700) (-5) 21 128 :=
  ⟨(.split (.box (-11) 41 256) (.box (-11) 43 256) (.box (-9) 41 256) (.split (.box (-19) 85 512) (.box (-19) 87 512) (.box (-17) 85 512) (.box (-17) 87 512))),by decide +kernel⟩

private theorem part3n529 : Verified (leaf row3 359600 550000 960700) (-5) 23 128 :=
  ⟨(.split (.box (-11) 45 256) (.box (-11) 47 256) (.split (.box (-19) 89 512) (.box (-19) 91 512) (.box (-17) 89 512) (.box (-17) 91 512)) (.split (.box (-19) 93 512) (.box (-19) 95 512) (.box (-17) 93 512) (.box (-17) 95 512))),by decide +kernel⟩

private theorem part3n525 : Verified (leaf row3 359600 550000 960700) (-3) 11 64 :=
  branch (-3) 11 64 part3n526 part3n527 part3n528 part3n529

private theorem part3n531 : Verified (leaf row3 359600 550000 960700) (-3) 17 128 :=
  ⟨(.split (.box (-7) 33 256) (.box (-7) 35 256) (.split (.box (-11) 65 512) (.box (-11) 67 512) (.box (-9) 65 512) (.box (-9) 67 512)) (.box (-5) 35 256)),by decide +kernel⟩

private theorem part3n532 : Verified (leaf row3 359600 550000 960700) (-3) 19 128 :=
  ⟨(.split (.split (.box (-15) 73 512) (.box (-15) 75 512) (.box (-13) 73 512) (.box (-13) 75 512)) (.split (.box (-15) 77 512) (.box (-15) 79 512) (.box (-13) 77 512) (.box (-13) 79 512)) (.box (-5) 37 256) (.box (-5) 39 256)),by decide +kernel⟩

private theorem part3n533 : Verified (leaf row3 359600 550000 960700) (-1) 17 128 :=
  ⟨(.box (-1) 17 128),by decide +kernel⟩

private theorem part3n534 : Verified (leaf row3 359600 550000 960700) (-1) 19 128 :=
  ⟨(.box (-1) 19 128),by decide +kernel⟩

private theorem part3n530 : Verified (leaf row3 359600 550000 960700) (-1) 9 64 :=
  branch (-1) 9 64 part3n531 part3n532 part3n533 part3n534

private theorem part3n535 : Verified (leaf row3 359600 550000 960700) (-1) 11 64 :=
  ⟨(.split (.split (.box (-7) 41 256) (.box (-7) 43 256) (.box (-5) 41 256) (.box (-5) 43 256)) (.box (-3) 23 128) (.box (-1) 21 128) (.box (-1) 23 128)),by decide +kernel⟩

private theorem part3n523 : Verified (leaf row3 359600 550000 960700) (-1) 5 32 :=
  branch (-1) 5 32 part3n524 part3n525 part3n530 part3n535

private theorem part3n538 : Verified (leaf row3 359600 550000 960700) (-7) 25 128 :=
  ⟨(.box (-7) 25 128),by decide +kernel⟩

private theorem part3n539 : Verified (leaf row3 359600 550000 960700) (-7) 27 128 :=
  ⟨(.split (.box (-15) 53 256) (.box (-15) 55 256) (.box (-13) 53 256) (.split (.box (-27) 109 512) (.box (-27) 111 512) (.box (-25) 109 512) (.box (-25) 111 512))),by decide +kernel⟩

private theorem part3n540 : Verified (leaf row3 359600 550000 960700) (-5) 25 128 :=
  ⟨(.split (.split (.box (-23) 97 512) (.box (-23) 99 512) (.box (-21) 97 512) (.box (-21) 99 512)) (.split (.box (-23) 101 512) (.box (-23) 103 512) (.box (-21) 101 512) (.box (-21) 103 512)) (.box (-9) 49 256) (.box (-9) 51 256)),by decide +kernel⟩

private theorem part3n541 : Verified (leaf row3 359600 550000 960700) (-5) 27 128 :=
  ⟨(.split (.split (.box (-23) 105 512) (.box (-23) 107 512) (.box (-21) 105 512) (.box (-21) 107 512)) (.box (-11) 55 256) (.box (-9) 53 256) (.box (-9) 55 256)),by decide +kernel⟩

private theorem part3n537 : Verified (leaf row3 359600 550000 960700) (-3) 13 64 :=
  branch (-3) 13 64 part3n538 part3n539 part3n540 part3n541

private theorem part3n543 : Verified (leaf row3 359600 550000 960700) (-7) 29 128 :=
  ⟨(.split (.box (-15) 57 256) (.box (-15) 59 256) (.split (.box (-27) 113 512) (.box (-27) 115 512) (.box (-25) 113 512) (.box (-25) 115 512)) (.split (.box (-27) 117 512) (.box (-27) 119 512) (.box (-25) 117 512) (.box (-25) 119 512))),by decide +kernel⟩

private theorem part3n544 : Verified (leaf row3 359600 550000 960700) (-7) 31 128 :=
  ⟨(.split (.box (-15) 61 256) (.box (-15) 63 256) (.box (-13) 61 256) (.box (-13) 63 256)),by decide +kernel⟩

private theorem part3n545 : Verified (leaf row3 359600 550000 960700) (-5) 29 128 :=
  ⟨(.box (-5) 29 128),by decide +kernel⟩

private theorem part3n546 : Verified (leaf row3 359600 550000 960700) (-5) 31 128 :=
  ⟨(.box (-5) 31 128),by decide +kernel⟩

private theorem part3n542 : Verified (leaf row3 359600 550000 960700) (-3) 15 64 :=
  branch (-3) 15 64 part3n543 part3n544 part3n545 part3n546

private theorem part3n547 : Verified (leaf row3 359600 550000 960700) (-1) 13 64 :=
  ⟨(.box (-1) 13 64),by decide +kernel⟩

private theorem part3n548 : Verified (leaf row3 359600 550000 960700) (-1) 15 64 :=
  ⟨(.box (-1) 15 64),by decide +kernel⟩

private theorem part3n536 : Verified (leaf row3 359600 550000 960700) (-1) 7 32 :=
  branch (-1) 7 32 part3n537 part3n542 part3n547 part3n548

private theorem part3n520 : Verified (leaf row3 359600 550000 960700) (-1) 3 16 :=
  branch (-1) 3 16 part3n521 part3n522 part3n523 part3n536

private theorem part3n244 : Verified (leaf row3 359600 550000 960700) (-1) 1 8 :=
  branch (-1) 1 8 part3n245 part3n250 part3n251 part3n520

private theorem part3n550 : Verified (leaf row3 359600 550000 960700) (-3) 5 16 :=
  ⟨(.box (-3) 5 16),by decide +kernel⟩

private theorem part3n551 : Verified (leaf row3 359600 550000 960700) (-3) 7 16 :=
  ⟨(.box (-3) 7 16),by decide +kernel⟩

private theorem part3n552 : Verified (leaf row3 359600 550000 960700) (-1) 5 16 :=
  ⟨(.split (.box (-3) 9 32) (.box (-3) 11 32) (.split (.split (.split (.box (-15) 65 256) (.box (-15) 67 256) (.box (-13) 65 256) (.box (-13) 67 256)) (.box (-7) 35 128) (.box (-5) 33 128) (.box (-5) 35 128)) (.box (-3) 19 64) (.box (-1) 17 64) (.box (-1) 19 64)) (.box (-1) 11 32)),by decide +kernel⟩

private theorem part3n553 : Verified (leaf row3 359600 550000 960700) (-1) 7 16 :=
  ⟨(.box (-1) 7 16),by decide +kernel⟩

private theorem part3n549 : Verified (leaf row3 359600 550000 960700) (-1) 3 8 :=
  branch (-1) 3 8 part3n550 part3n551 part3n552 part3n553

private theorem part3n241 : Verified (leaf row3 359600 550000 960700) (-1) 1 4 :=
  branch (-1) 1 4 part3n242 part3n243 part3n244 part3n549

private theorem part3n554 : Verified (leaf row3 359600 550000 960700) (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem part3n238 : Verified (leaf row3 359600 550000 960700) (-1) 1 2 :=
  branch (-1) 1 2 part3n239 part3n240 part3n241 part3n554

private theorem part3n556 : Verified (leaf row3 359600 550000 960700) 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem part3n558 : Verified (leaf row3 359600 550000 960700) 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem part3n560 : Verified (leaf row3 359600 550000 960700) 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem part3n562 : Verified (leaf row3 359600 550000 960700) 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem part3n564 : Verified (leaf row3 359600 550000 960700) 1 (-3) 64 :=
  ⟨(.box 1 (-3) 64),by decide +kernel⟩

private theorem part3n566 : Verified (leaf row3 359600 550000 960700) 1 (-3) 128 :=
  ⟨(.box 1 (-3) 128),by decide +kernel⟩

private theorem part3n567 : Verified (leaf row3 359600 550000 960700) 1 (-1) 128 :=
  ⟨(.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.split (.box 1 (-3) 4096) (.box 1 (-1) 4096) (.box 3 (-3) 4096) (.box 3 (-1) 4096)) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)),by decide +kernel⟩

private theorem part3n568 : Verified (leaf row3 359600 550000 960700) 3 (-3) 128 :=
  ⟨(.box 3 (-3) 128),by decide +kernel⟩

private theorem part3n569 : Verified (leaf row3 359600 550000 960700) 3 (-1) 128 :=
  ⟨(.box 3 (-1) 128),by decide +kernel⟩

private theorem part3n565 : Verified (leaf row3 359600 550000 960700) 1 (-1) 64 :=
  branch 1 (-1) 64 part3n566 part3n567 part3n568 part3n569

private theorem part3n570 : Verified (leaf row3 359600 550000 960700) 3 (-3) 64 :=
  ⟨(.box 3 (-3) 64),by decide +kernel⟩

private theorem part3n571 : Verified (leaf row3 359600 550000 960700) 3 (-1) 64 :=
  ⟨(.box 3 (-1) 64),by decide +kernel⟩

private theorem part3n563 : Verified (leaf row3 359600 550000 960700) 1 (-1) 32 :=
  branch 1 (-1) 32 part3n564 part3n565 part3n570 part3n571

private theorem part3n572 : Verified (leaf row3 359600 550000 960700) 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem part3n573 : Verified (leaf row3 359600 550000 960700) 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem part3n561 : Verified (leaf row3 359600 550000 960700) 1 (-1) 16 :=
  branch 1 (-1) 16 part3n562 part3n563 part3n572 part3n573

private theorem part3n574 : Verified (leaf row3 359600 550000 960700) 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem part3n575 : Verified (leaf row3 359600 550000 960700) 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem part3n559 : Verified (leaf row3 359600 550000 960700) 1 (-1) 8 :=
  branch 1 (-1) 8 part3n560 part3n561 part3n574 part3n575

private theorem part3n576 : Verified (leaf row3 359600 550000 960700) 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem part3n577 : Verified (leaf row3 359600 550000 960700) 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem part3n557 : Verified (leaf row3 359600 550000 960700) 1 (-1) 4 :=
  branch 1 (-1) 4 part3n558 part3n559 part3n576 part3n577

private theorem part3n578 : Verified (leaf row3 359600 550000 960700) 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem part3n579 : Verified (leaf row3 359600 550000 960700) 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem part3n555 : Verified (leaf row3 359600 550000 960700) 1 (-1) 2 :=
  branch 1 (-1) 2 part3n556 part3n557 part3n578 part3n579

private theorem part3n590 : Verified (leaf row3 359600 550000 960700) 1 1 2048 :=
  ⟨(.split (.box 1 1 4096) (.box 1 3 4096) (.box 3 1 4096) (.box 3 3 4096)),by decide +kernel⟩

private theorem part3n591 : Verified (leaf row3 359600 550000 960700) 1 3 2048 :=
  ⟨(.split (.split (.box 1 9 8192) (.box 1 11 8192) (.box 3 9 8192) (.box 3 11 8192)) (.split (.box 1 13 8192) (.split (.box 1 29 16384) (.box 1 31 16384) (.box 3 29 16384) (.box 3 31 16384)) (.box 3 13 8192) (.box 3 15 8192)) (.box 3 5 4096) (.box 3 7 4096)),by decide +kernel⟩

private theorem part3n592 : Verified (leaf row3 359600 550000 960700) 3 1 2048 :=
  ⟨(.split (.box 5 1 4096) (.box 5 3 4096) (.box 7 1 4096) (.box 7 3 4096)),by decide +kernel⟩

private theorem part3n594 : Verified (leaf row3 359600 550000 960700) 5 5 4096 :=
  ⟨(.split (.box 9 9 8192) (.box 9 11 8192) (.box 11 9 8192) (.box 11 11 8192)),by decide +kernel⟩

private theorem part3n595 : Verified (leaf row3 359600 550000 960700) 5 7 4096 :=
  ⟨(.split (.box 9 13 8192) (.box 9 15 8192) (.box 11 13 8192) (.box 11 15 8192)),by decide +kernel⟩

private theorem part3n596 : Verified (leaf row3 359600 550000 960700) 7 5 4096 :=
  ⟨(.split (.box 13 9 8192) (.box 13 11 8192) (.box 15 9 8192) (.box 15 11 8192)),by decide +kernel⟩

private theorem part3n598 : Verified (leaf row3 359600 550000 960700) 13 13 8192 :=
  ⟨(.split (.box 25 25 16384) (.box 25 27 16384) (.box 27 25 16384) (.box 27 27 16384)),by decide +kernel⟩

private theorem part3n599 : Verified (leaf row3 359600 550000 960700) 13 15 8192 :=
  ⟨(.split (.box 25 29 16384) (.box 25 31 16384) (.box 27 29 16384) (.box 27 31 16384)),by decide +kernel⟩

private theorem part3n600 : Verified (leaf row3 359600 550000 960700) 15 13 8192 :=
  ⟨(.split (.box 29 25 16384) (.box 29 27 16384) (.box 31 25 16384) (.box 31 27 16384)),by decide +kernel⟩

private theorem part3n602 : Verified (leaf row3 359600 550000 960700) 29 29 16384 :=
  ⟨(.split (.box 57 57 32768) (.box 57 59 32768) (.box 59 57 32768) (.box 59 59 32768)),by decide +kernel⟩

private theorem part3n603 : Verified (leaf row3 359600 550000 960700) 29 31 16384 :=
  ⟨(.split (.box 57 61 32768) (.box 57 63 32768) (.split (.box 117 121 65536) (.box 117 123 65536) (.box 119 121 65536) (.box 119 123 65536)) (.split (.box 117 125 65536) (.box 117 127 65536) (.box 119 125 65536) (.box 119 127 65536))),by decide +kernel⟩

private theorem part3n604 : Verified (leaf row3 359600 550000 960700) 31 29 16384 :=
  ⟨(.split (.box 61 57 32768) (.split (.box 121 117 65536) (.box 121 119 65536) (.box 123 117 65536) (.box 123 119 65536)) (.box 63 57 32768) (.box 63 59 32768)),by decide +kernel⟩

private theorem part3n606 : Verified (leaf row3 359600 550000 960700) 61 61 32768 :=
  ⟨(.split (.box 121 121 65536) (.box 121 123 65536) (.box 123 121 65536) (.split (.box 245 245 131072) (.box 245 247 131072) (.box 247 245 131072) (.box 247 247 131072))),by decide +kernel⟩

private theorem part3n607 : Verified (leaf row3 359600 550000 960700) 61 63 32768 :=
  ⟨(.split (.box 121 125 65536) (.box 121 127 65536) (.split (.box 245 249 131072) (.box 245 251 131072) (.box 247 249 131072) (.box 247 251 131072)) (.split (.box 245 253 131072) (.box 245 255 131072) (.box 247 253 131072) (.box 247 255 131072))),by decide +kernel⟩

private theorem part3n608 : Verified (leaf row3 359600 550000 960700) 63 61 32768 :=
  ⟨(.split (.box 125 121 65536) (.split (.box 249 245 131072) (.box 249 247 131072) (.box 251 245 131072) (.box 251 247 131072)) (.box 127 121 65536) (.box 127 123 65536)),by decide +kernel⟩

private theorem part3n610 : Verified (leaf row3 359600 550000 960700) 125 125 65536 :=
  ⟨(.split (.box 249 249 131072) (.split (.box 497 501 262144) (.box 497 503 262144) (.box 499 501 262144) (.box 499 503 262144)) (.split (.box 501 497 262144) (.box 501 499 262144) (.box 503 497 262144) (.box 503 499 262144)) (.box 251 251 131072)),by decide +kernel⟩

private theorem part3n611 : Verified (leaf row3 359600 550000 960700) 125 127 65536 :=
  ⟨(.split (.box 249 253 131072) (.box 249 255 131072) (.box 251 253 131072) (.box 251 255 131072)),by decide +kernel⟩

private theorem part3n612 : Verified (leaf row3 359600 550000 960700) 127 125 65536 :=
  ⟨(.split (.box 253 249 131072) (.box 253 251 131072) (.box 255 249 131072) (.box 255 251 131072)),by decide +kernel⟩

private theorem part3n613 : Verified (leaf row3 359600 550000 960700) 127 127 65536 :=
  ⟨(.split (.box 253 253 131072) (.box 253 255 131072) (.box 255 253 131072) (.box 255 255 131072)),by decide +kernel⟩

private theorem part3n609 : Verified (leaf row3 359600 550000 960700) 63 63 32768 :=
  branch 63 63 32768 part3n610 part3n611 part3n612 part3n613

private theorem part3n605 : Verified (leaf row3 359600 550000 960700) 31 31 16384 :=
  branch 31 31 16384 part3n606 part3n607 part3n608 part3n609

private theorem part3n601 : Verified (leaf row3 359600 550000 960700) 15 15 8192 :=
  branch 15 15 8192 part3n602 part3n603 part3n604 part3n605

private theorem part3n597 : Verified (leaf row3 359600 550000 960700) 7 7 4096 :=
  branch 7 7 4096 part3n598 part3n599 part3n600 part3n601

private theorem part3n593 : Verified (leaf row3 359600 550000 960700) 3 3 2048 :=
  branch 3 3 2048 part3n594 part3n595 part3n596 part3n597

private theorem part3n589 : Verified (leaf row3 359600 550000 960700) 1 1 1024 :=
  branch 1 1 1024 part3n590 part3n591 part3n592 part3n593

private theorem part3n617 : Verified (leaf row3 359600 550000 960700) 1 17 8192 :=
  ⟨(.split (.box 1 33 16384) (.split (.box 1 69 32768) (.box 1 71 32768) (.box 3 69 32768) (.box 3 71 32768)) (.box 3 33 16384) (.box 3 35 16384)),by decide +kernel⟩

private theorem part3n618 : Verified (leaf row3 359600 550000 960700) 1 19 8192 :=
  ⟨(.split (.split (.box 1 73 32768) (.box 1 75 32768) (.box 3 73 32768) (.box 3 75 32768)) (.split (.box 1 77 32768) (.box 1 79 32768) (.box 3 77 32768) (.box 3 79 32768)) (.box 3 37 16384) (.box 3 39 16384)),by decide +kernel⟩

private theorem part3n619 : Verified (leaf row3 359600 550000 960700) 3 17 8192 :=
  ⟨(.box 3 17 8192),by decide +kernel⟩

private theorem part3n620 : Verified (leaf row3 359600 550000 960700) 3 19 8192 :=
  ⟨(.box 3 19 8192),by decide +kernel⟩

private theorem part3n616 : Verified (leaf row3 359600 550000 960700) 1 9 4096 :=
  branch 1 9 4096 part3n617 part3n618 part3n619 part3n620

private theorem part3n622 : Verified (leaf row3 359600 550000 960700) 1 21 8192 :=
  ⟨(.split (.split (.box 1 81 32768) (.box 1 83 32768) (.box 3 81 32768) (.box 3 83 32768)) (.box 1 43 16384) (.box 3 41 16384) (.box 3 43 16384)),by decide +kernel⟩

private theorem part3n623 : Verified (leaf row3 359600 550000 960700) 1 23 8192 :=
  ⟨(.split (.box 1 45 16384) (.box 1 47 16384) (.box 3 45 16384) (.box 3 47 16384)),by decide +kernel⟩

private theorem part3n624 : Verified (leaf row3 359600 550000 960700) 3 21 8192 :=
  ⟨(.split (.box 5 41 16384) (.box 5 43 16384) (.box 7 41 16384) (.box 7 43 16384)),by decide +kernel⟩

private theorem part3n625 : Verified (leaf row3 359600 550000 960700) 3 23 8192 :=
  ⟨(.split (.box 5 45 16384) (.box 5 47 16384) (.box 7 45 16384) (.box 7 47 16384)),by decide +kernel⟩

private theorem part3n621 : Verified (leaf row3 359600 550000 960700) 1 11 4096 :=
  branch 1 11 4096 part3n622 part3n623 part3n624 part3n625

private theorem part3n626 : Verified (leaf row3 359600 550000 960700) 3 9 4096 :=
  ⟨(.box 3 9 4096),by decide +kernel⟩

private theorem part3n627 : Verified (leaf row3 359600 550000 960700) 3 11 4096 :=
  ⟨(.split (.box 5 21 8192) (.box 5 23 8192) (.box 7 21 8192) (.box 7 23 8192)),by decide +kernel⟩

private theorem part3n615 : Verified (leaf row3 359600 550000 960700) 1 5 2048 :=
  branch 1 5 2048 part3n616 part3n621 part3n626 part3n627

private theorem part3n629 : Verified (leaf row3 359600 550000 960700) 1 13 4096 :=
  ⟨(.split (.split (.box 1 49 16384) (.box 1 51 16384) (.box 3 49 16384) (.box 3 51 16384)) (.box 1 27 8192) (.box 3 25 8192) (.box 3 27 8192)),by decide +kernel⟩

private theorem part3n630 : Verified (leaf row3 359600 550000 960700) 1 15 4096 :=
  ⟨(.split (.box 1 29 8192) (.box 1 31 8192) (.box 3 29 8192) (.box 3 31 8192)),by decide +kernel⟩

private theorem part3n631 : Verified (leaf row3 359600 550000 960700) 3 13 4096 :=
  ⟨(.split (.box 5 25 8192) (.box 5 27 8192) (.box 7 25 8192) (.box 7 27 8192)),by decide +kernel⟩

private theorem part3n632 : Verified (leaf row3 359600 550000 960700) 3 15 4096 :=
  ⟨(.split (.box 5 29 8192) (.box 5 31 8192) (.box 7 29 8192) (.box 7 31 8192)),by decide +kernel⟩

private theorem part3n628 : Verified (leaf row3 359600 550000 960700) 1 7 2048 :=
  branch 1 7 2048 part3n629 part3n630 part3n631 part3n632

private theorem part3n634 : Verified (leaf row3 359600 550000 960700) 5 9 4096 :=
  ⟨(.split (.box 9 17 8192) (.box 9 19 8192) (.box 11 17 8192) (.box 11 19 8192)),by decide +kernel⟩

private theorem part3n635 : Verified (leaf row3 359600 550000 960700) 5 11 4096 :=
  ⟨(.box 5 11 4096),by decide +kernel⟩

private theorem part3n637 : Verified (leaf row3 359600 550000 960700) 13 17 8192 :=
  ⟨(.split (.box 25 33 16384) (.box 25 35 16384) (.box 27 33 16384) (.box 27 35 16384)),by decide +kernel⟩

private theorem part3n638 : Verified (leaf row3 359600 550000 960700) 13 19 8192 :=
  ⟨(.box 13 19 8192),by decide +kernel⟩

private theorem part3n640 : Verified (leaf row3 359600 550000 960700) 29 33 16384 :=
  ⟨(.split (.box 57 65 32768) (.box 57 67 32768) (.box 59 65 32768) (.box 59 67 32768)),by decide +kernel⟩

private theorem part3n641 : Verified (leaf row3 359600 550000 960700) 29 35 16384 :=
  ⟨(.box 29 35 16384),by decide +kernel⟩

private theorem part3n642 : Verified (leaf row3 359600 550000 960700) 31 33 16384 :=
  ⟨(.split (.split (.box 121 129 65536) (.box 121 131 65536) (.box 123 129 65536) (.box 123 131 65536)) (.box 61 67 32768) (.split (.box 125 129 65536) (.box 125 131 65536) (.box 127 129 65536) (.box 127 131 65536)) (.box 63 67 32768)),by decide +kernel⟩

private theorem part3n643 : Verified (leaf row3 359600 550000 960700) 31 35 16384 :=
  ⟨(.split (.box 61 69 32768) (.box 61 71 32768) (.box 63 69 32768) (.box 63 71 32768)),by decide +kernel⟩

private theorem part3n639 : Verified (leaf row3 359600 550000 960700) 15 17 8192 :=
  branch 15 17 8192 part3n640 part3n641 part3n642 part3n643

private theorem part3n644 : Verified (leaf row3 359600 550000 960700) 15 19 8192 :=
  ⟨(.split (.box 29 37 16384) (.box 29 39 16384) (.box 31 37 16384) (.box 31 39 16384)),by decide +kernel⟩

private theorem part3n636 : Verified (leaf row3 359600 550000 960700) 7 9 4096 :=
  branch 7 9 4096 part3n637 part3n638 part3n639 part3n644

private theorem part3n645 : Verified (leaf row3 359600 550000 960700) 7 11 4096 :=
  ⟨(.split (.box 13 21 8192) (.box 13 23 8192) (.box 15 21 8192) (.box 15 23 8192)),by decide +kernel⟩

private theorem part3n633 : Verified (leaf row3 359600 550000 960700) 3 5 2048 :=
  branch 3 5 2048 part3n634 part3n635 part3n636 part3n645

private theorem part3n646 : Verified (leaf row3 359600 550000 960700) 3 7 2048 :=
  ⟨(.split (.box 5 13 4096) (.box 5 15 4096) (.box 7 13 4096) (.box 7 15 4096)),by decide +kernel⟩

private theorem part3n614 : Verified (leaf row3 359600 550000 960700) 1 3 1024 :=
  branch 1 3 1024 part3n615 part3n628 part3n633 part3n646

private theorem part3n648 : Verified (leaf row3 359600 550000 960700) 5 1 2048 :=
  ⟨(.box 5 1 2048),by decide +kernel⟩

private theorem part3n649 : Verified (leaf row3 359600 550000 960700) 5 3 2048 :=
  ⟨(.split (.box 9 5 4096) (.split (.box 17 13 8192) (.split (.box 33 29 16384) (.split (.box 65 61 32768) (.split (.box 129 125 65536) (.box 129 127 65536) (.box 131 125 65536) (.box 131 127 65536)) (.box 67 61 32768) (.box 67 63 32768)) (.box 35 29 16384) (.box 35 31 16384)) (.box 19 13 8192) (.box 19 15 8192)) (.box 11 5 4096) (.box 11 7 4096)),by decide +kernel⟩

private theorem part3n650 : Verified (leaf row3 359600 550000 960700) 7 1 2048 :=
  ⟨(.box 7 1 2048),by decide +kernel⟩

private theorem part3n651 : Verified (leaf row3 359600 550000 960700) 7 3 2048 :=
  ⟨(.box 7 3 2048),by decide +kernel⟩

private theorem part3n647 : Verified (leaf row3 359600 550000 960700) 3 1 1024 :=
  branch 3 1 1024 part3n648 part3n649 part3n650 part3n651

private theorem part3n655 : Verified (leaf row3 359600 550000 960700) 17 17 8192 :=
  ⟨(.split (.split (.split (.box 129 129 65536) (.box 129 131 65536) (.box 131 129 65536) (.box 131 131 65536)) (.box 65 67 32768) (.box 67 65 32768) (.box 67 67 32768)) (.box 33 35 16384) (.box 35 33 16384) (.box 35 35 16384)),by decide +kernel⟩

private theorem part3n656 : Verified (leaf row3 359600 550000 960700) 17 19 8192 :=
  ⟨(.split (.box 33 37 16384) (.box 33 39 16384) (.box 35 37 16384) (.box 35 39 16384)),by decide +kernel⟩

private theorem part3n657 : Verified (leaf row3 359600 550000 960700) 19 17 8192 :=
  ⟨(.split (.box 37 33 16384) (.box 37 35 16384) (.box 39 33 16384) (.box 39 35 16384)),by decide +kernel⟩

private theorem part3n658 : Verified (leaf row3 359600 550000 960700) 19 19 8192 :=
  ⟨(.box 19 19 8192),by decide +kernel⟩

private theorem part3n654 : Verified (leaf row3 359600 550000 960700) 9 9 4096 :=
  branch 9 9 4096 part3n655 part3n656 part3n657 part3n658

private theorem part3n659 : Verified (leaf row3 359600 550000 960700) 9 11 4096 :=
  ⟨(.split (.box 17 21 8192) (.box 17 23 8192) (.box 19 21 8192) (.box 19 23 8192)),by decide +kernel⟩

private theorem part3n660 : Verified (leaf row3 359600 550000 960700) 11 9 4096 :=
  ⟨(.split (.box 21 17 8192) (.box 21 19 8192) (.box 23 17 8192) (.box 23 19 8192)),by decide +kernel⟩

private theorem part3n661 : Verified (leaf row3 359600 550000 960700) 11 11 4096 :=
  ⟨(.split (.box 21 21 8192) (.box 21 23 8192) (.box 23 21 8192) (.box 23 23 8192)),by decide +kernel⟩

private theorem part3n653 : Verified (leaf row3 359600 550000 960700) 5 5 2048 :=
  branch 5 5 2048 part3n654 part3n659 part3n660 part3n661

private theorem part3n662 : Verified (leaf row3 359600 550000 960700) 5 7 2048 :=
  ⟨(.split (.box 9 13 4096) (.box 9 15 4096) (.box 11 13 4096) (.box 11 15 4096)),by decide +kernel⟩

private theorem part3n663 : Verified (leaf row3 359600 550000 960700) 7 5 2048 :=
  ⟨(.split (.box 13 9 4096) (.box 13 11 4096) (.box 15 9 4096) (.box 15 11 4096)),by decide +kernel⟩

private theorem part3n664 : Verified (leaf row3 359600 550000 960700) 7 7 2048 :=
  ⟨(.split (.box 13 13 4096) (.box 13 15 4096) (.box 15 13 4096) (.box 15 15 4096)),by decide +kernel⟩

private theorem part3n652 : Verified (leaf row3 359600 550000 960700) 3 3 1024 :=
  branch 3 3 1024 part3n653 part3n662 part3n663 part3n664

private theorem part3n588 : Verified (leaf row3 359600 550000 960700) 1 1 512 :=
  branch 1 1 512 part3n589 part3n614 part3n647 part3n652

private theorem part3n666 : Verified (leaf row3 359600 550000 960700) 1 5 1024 :=
  ⟨(.split (.split (.box 1 17 4096) (.box 1 19 4096) (.box 3 17 4096) (.box 3 19 4096)) (.box 1 11 2048) (.split (.box 5 17 4096) (.box 5 19 4096) (.box 7 17 4096) (.box 7 19 4096)) (.split (.box 5 21 4096) (.box 5 23 4096) (.box 7 21 4096) (.box 7 23 4096))),by decide +kernel⟩

private theorem part3n667 : Verified (leaf row3 359600 550000 960700) 1 7 1024 :=
  ⟨(.split (.box 1 13 2048) (.box 1 15 2048) (.box 3 13 2048) (.box 3 15 2048)),by decide +kernel⟩

private theorem part3n668 : Verified (leaf row3 359600 550000 960700) 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem part3n669 : Verified (leaf row3 359600 550000 960700) 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem part3n665 : Verified (leaf row3 359600 550000 960700) 1 3 512 :=
  branch 1 3 512 part3n666 part3n667 part3n668 part3n669

private theorem part3n670 : Verified (leaf row3 359600 550000 960700) 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.split (.box 9 5 2048) (.box 9 7 2048) (.box 11 5 2048) (.box 11 7 2048)) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem part3n671 : Verified (leaf row3 359600 550000 960700) 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.box 5 7 1024) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem part3n587 : Verified (leaf row3 359600 550000 960700) 1 1 256 :=
  branch 1 1 256 part3n588 part3n665 part3n670 part3n671

private theorem part3n673 : Verified (leaf row3 359600 550000 960700) 1 5 512 :=
  ⟨(.split (.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)) (.box 1 11 1024) (.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)) (.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048))),by decide +kernel⟩

private theorem part3n674 : Verified (leaf row3 359600 550000 960700) 1 7 512 :=
  ⟨(.split (.box 1 13 1024) (.box 1 15 1024) (.box 3 13 1024) (.box 3 15 1024)),by decide +kernel⟩

private theorem part3n675 : Verified (leaf row3 359600 550000 960700) 3 5 512 :=
  ⟨(.split (.box 5 9 1024) (.box 5 11 1024) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem part3n676 : Verified (leaf row3 359600 550000 960700) 3 7 512 :=
  ⟨(.split (.box 5 13 1024) (.box 5 15 1024) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem part3n672 : Verified (leaf row3 359600 550000 960700) 1 3 256 :=
  branch 1 3 256 part3n673 part3n674 part3n675 part3n676

private theorem part3n677 : Verified (leaf row3 359600 550000 960700) 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem part3n678 : Verified (leaf row3 359600 550000 960700) 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.box 5 7 512) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem part3n586 : Verified (leaf row3 359600 550000 960700) 1 1 128 :=
  branch 1 1 128 part3n587 part3n672 part3n677 part3n678

private theorem part3n680 : Verified (leaf row3 359600 550000 960700) 1 5 256 :=
  ⟨(.split (.split (.box 1 17 1024) (.box 1 19 1024) (.box 3 17 1024) (.box 3 19 1024)) (.split (.box 1 21 1024) (.box 1 23 1024) (.box 3 21 1024) (.box 3 23 1024)) (.box 3 9 512) (.box 3 11 512)),by decide +kernel⟩

private theorem part3n681 : Verified (leaf row3 359600 550000 960700) 1 7 256 :=
  ⟨(.split (.split (.box 1 25 1024) (.box 1 27 1024) (.box 3 25 1024) (.box 3 27 1024)) (.split (.box 1 29 1024) (.box 1 31 1024) (.box 3 29 1024) (.box 3 31 1024)) (.box 3 13 512) (.box 3 15 512)),by decide +kernel⟩

private theorem part3n682 : Verified (leaf row3 359600 550000 960700) 3 5 256 :=
  ⟨(.box 3 5 256),by decide +kernel⟩

private theorem part3n683 : Verified (leaf row3 359600 550000 960700) 3 7 256 :=
  ⟨(.box 3 7 256),by decide +kernel⟩

private theorem part3n679 : Verified (leaf row3 359600 550000 960700) 1 3 128 :=
  branch 1 3 128 part3n680 part3n681 part3n682 part3n683

private theorem part3n684 : Verified (leaf row3 359600 550000 960700) 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem part3n685 : Verified (leaf row3 359600 550000 960700) 3 3 128 :=
  ⟨(.box 3 3 128),by decide +kernel⟩

private theorem part3n585 : Verified (leaf row3 359600 550000 960700) 1 1 64 :=
  branch 1 1 64 part3n586 part3n679 part3n684 part3n685

private theorem part3n686 : Verified (leaf row3 359600 550000 960700) 1 3 64 :=
  ⟨(.split (.split (.split (.box 1 17 512) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.box 1 11 256) (.box 3 9 256) (.box 3 11 256)) (.split (.box 1 13 256) (.box 1 15 256) (.box 3 13 256) (.box 3 15 256)) (.box 3 5 128) (.box 3 7 128)),by decide +kernel⟩

private theorem part3n687 : Verified (leaf row3 359600 550000 960700) 3 1 64 :=
  ⟨(.split (.box 5 1 128) (.box 5 3 128) (.box 7 1 128) (.box 7 3 128)),by decide +kernel⟩

private theorem part3n688 : Verified (leaf row3 359600 550000 960700) 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem part3n584 : Verified (leaf row3 359600 550000 960700) 1 1 32 :=
  branch 1 1 32 part3n585 part3n686 part3n687 part3n688

private theorem part3n689 : Verified (leaf row3 359600 550000 960700) 1 3 32 :=
  ⟨(.split (.split (.box 1 9 128) (.box 1 11 128) (.box 3 9 128) (.box 3 11 128)) (.box 1 7 64) (.box 3 5 64) (.box 3 7 64)),by decide +kernel⟩

private theorem part3n690 : Verified (leaf row3 359600 550000 960700) 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem part3n691 : Verified (leaf row3 359600 550000 960700) 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem part3n583 : Verified (leaf row3 359600 550000 960700) 1 1 16 :=
  branch 1 1 16 part3n584 part3n689 part3n690 part3n691

private theorem part3n692 : Verified (leaf row3 359600 550000 960700) 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem part3n693 : Verified (leaf row3 359600 550000 960700) 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem part3n694 : Verified (leaf row3 359600 550000 960700) 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem part3n582 : Verified (leaf row3 359600 550000 960700) 1 1 8 :=
  branch 1 1 8 part3n583 part3n692 part3n693 part3n694

private theorem part3n695 : Verified (leaf row3 359600 550000 960700) 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem part3n696 : Verified (leaf row3 359600 550000 960700) 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem part3n697 : Verified (leaf row3 359600 550000 960700) 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem part3n581 : Verified (leaf row3 359600 550000 960700) 1 1 4 :=
  branch 1 1 4 part3n582 part3n695 part3n696 part3n697

private theorem part3n698 : Verified (leaf row3 359600 550000 960700) 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem part3n699 : Verified (leaf row3 359600 550000 960700) 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem part3n700 : Verified (leaf row3 359600 550000 960700) 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem part3n580 : Verified (leaf row3 359600 550000 960700) 1 1 2 :=
  branch 1 1 2 part3n581 part3n698 part3n699 part3n700

private theorem part3n0 : Verified (leaf row3 359600 550000 960700) 0 0 1 :=
  branch 0 0 1 part3n1 part3n238 part3n555 part3n580

theorem checked3 : Verified (leaf row3 359600 550000 960700) 0 0 1 := part3n0

end Page.Twin
