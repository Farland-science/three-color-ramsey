module

public import TwinCheck

@[expose] public section

open Page.Box
namespace Page.Twin

private theorem part2n2 : Verified (leaf row2 307600 500000 907350) (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem part2n3 : Verified (leaf row2 307600 500000 907350) (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem part2n4 : Verified (leaf row2 307600 500000 907350) (-1) (-3) 4 :=
  ⟨(.box (-1) (-3) 4),by decide +kernel⟩

private theorem part2n6 : Verified (leaf row2 307600 500000 907350) (-3) (-3) 8 :=
  ⟨(.box (-3) (-3) 8),by decide +kernel⟩

private theorem part2n7 : Verified (leaf row2 307600 500000 907350) (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.box (-5) (-3) 16) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.split (.box (-19) (-3) 64) (.box (-19) (-1) 64) (.box (-17) (-3) 64) (.box (-17) (-1) 64)))),by decide +kernel⟩

private theorem part2n8 : Verified (leaf row2 307600 500000 907350) (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.box (-3) (-5) 16) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem part2n10 : Verified (leaf row2 307600 500000 907350) (-3) (-3) 16 :=
  ⟨(.split (.box (-7) (-7) 32) (.box (-7) (-5) 32) (.box (-5) (-7) 32) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.split (.box (-19) (-19) 128) (.box (-19) (-17) 128) (.box (-17) (-19) 128) (.box (-17) (-17) 128)))),by decide +kernel⟩

private theorem part2n12 : Verified (leaf row2 307600 500000 907350) (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.box (-15) (-5) 64) (.box (-13) (-7) 64) (.box (-13) (-5) 64)),by decide +kernel⟩

private theorem part2n13 : Verified (leaf row2 307600 500000 907350) (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.box (-13) (-3) 64) (.box (-13) (-1) 64)),by decide +kernel⟩

private theorem part2n14 : Verified (leaf row2 307600 500000 907350) (-5) (-3) 32 :=
  ⟨(.split (.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)) (.box (-11) (-5) 64) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem part2n16 : Verified (leaf row2 307600 500000 907350) (-11) (-3) 64 :=
  ⟨(.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)),by decide +kernel⟩

private theorem part2n17 : Verified (leaf row2 307600 500000 907350) (-11) (-1) 64 :=
  ⟨(.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem part2n18 : Verified (leaf row2 307600 500000 907350) (-9) (-3) 64 :=
  ⟨(.split (.box (-19) (-7) 128) (.box (-19) (-5) 128) (.box (-17) (-7) 128) (.box (-17) (-5) 128)),by decide +kernel⟩

private theorem part2n19 : Verified (leaf row2 307600 500000 907350) (-9) (-1) 64 :=
  ⟨(.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.box (-17) (-3) 128) (.box (-17) (-1) 128)),by decide +kernel⟩

private theorem part2n15 : Verified (leaf row2 307600 500000 907350) (-5) (-1) 32 :=
  branch (-5) (-1) 32 part2n16 part2n17 part2n18 part2n19

private theorem part2n11 : Verified (leaf row2 307600 500000 907350) (-3) (-1) 16 :=
  branch (-3) (-1) 16 part2n12 part2n13 part2n14 part2n15

private theorem part2n20 : Verified (leaf row2 307600 500000 907350) (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem part2n22 : Verified (leaf row2 307600 500000 907350) (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem part2n24 : Verified (leaf row2 307600 500000 907350) (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.box (-15) (-5) 128) (.box (-13) (-7) 128) (.box (-13) (-5) 128)),by decide +kernel⟩

private theorem part2n25 : Verified (leaf row2 307600 500000 907350) (-7) (-1) 64 :=
  ⟨(.split (.box (-15) (-3) 128) (.box (-15) (-1) 128) (.box (-13) (-3) 128) (.box (-13) (-1) 128)),by decide +kernel⟩

private theorem part2n26 : Verified (leaf row2 307600 500000 907350) (-5) (-3) 64 :=
  ⟨(.split (.box (-11) (-7) 128) (.box (-11) (-5) 128) (.box (-9) (-7) 128) (.box (-9) (-5) 128)),by decide +kernel⟩

private theorem part2n27 : Verified (leaf row2 307600 500000 907350) (-5) (-1) 64 :=
  ⟨(.split (.box (-11) (-3) 128) (.box (-11) (-1) 128) (.split (.box (-19) (-7) 256) (.box (-19) (-5) 256) (.box (-17) (-7) 256) (.box (-17) (-5) 256)) (.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.box (-17) (-3) 256) (.box (-17) (-1) 256))),by decide +kernel⟩

private theorem part2n23 : Verified (leaf row2 307600 500000 907350) (-3) (-1) 32 :=
  branch (-3) (-1) 32 part2n24 part2n25 part2n26 part2n27

private theorem part2n28 : Verified (leaf row2 307600 500000 907350) (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.box (-7) (-9) 128) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem part2n30 : Verified (leaf row2 307600 500000 907350) (-3) (-3) 64 :=
  ⟨(.split (.box (-7) (-7) 128) (.box (-7) (-5) 128) (.box (-5) (-7) 128) (.box (-5) (-5) 128)),by decide +kernel⟩

private theorem part2n32 : Verified (leaf row2 307600 500000 907350) (-7) (-3) 128 :=
  ⟨(.split (.box (-15) (-7) 256) (.box (-15) (-5) 256) (.box (-13) (-7) 256) (.box (-13) (-5) 256)),by decide +kernel⟩

private theorem part2n33 : Verified (leaf row2 307600 500000 907350) (-7) (-1) 128 :=
  ⟨(.split (.box (-15) (-3) 256) (.box (-15) (-1) 256) (.box (-13) (-3) 256) (.box (-13) (-1) 256)),by decide +kernel⟩

private theorem part2n34 : Verified (leaf row2 307600 500000 907350) (-5) (-3) 128 :=
  ⟨(.box (-5) (-3) 128),by decide +kernel⟩

private theorem part2n35 : Verified (leaf row2 307600 500000 907350) (-5) (-1) 128 :=
  ⟨(.split (.box (-11) (-3) 256) (.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)) (.box (-9) (-3) 256) (.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512))),by decide +kernel⟩

private theorem part2n31 : Verified (leaf row2 307600 500000 907350) (-3) (-1) 64 :=
  branch (-3) (-1) 64 part2n32 part2n33 part2n34 part2n35

private theorem part2n36 : Verified (leaf row2 307600 500000 907350) (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.box (-3) (-5) 128) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem part2n38 : Verified (leaf row2 307600 500000 907350) (-3) (-3) 128 :=
  ⟨(.split (.box (-7) (-7) 256) (.box (-7) (-5) 256) (.box (-5) (-7) 256) (.box (-5) (-5) 256)),by decide +kernel⟩

private theorem part2n39 : Verified (leaf row2 307600 500000 907350) (-3) (-1) 128 :=
  ⟨(.split (.box (-7) (-3) 256) (.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.box (-13) (-3) 512) (.box (-13) (-1) 512)) (.split (.box (-11) (-7) 512) (.box (-11) (-5) 512) (.box (-9) (-7) 512) (.box (-9) (-5) 512)) (.split (.box (-11) (-3) 512) (.box (-11) (-1) 512) (.box (-9) (-3) 512) (.box (-9) (-1) 512))),by decide +kernel⟩

private theorem part2n40 : Verified (leaf row2 307600 500000 907350) (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.box (-7) (-9) 512) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem part2n42 : Verified (leaf row2 307600 500000 907350) (-3) (-3) 256 :=
  ⟨(.split (.box (-7) (-7) 512) (.box (-7) (-5) 512) (.box (-5) (-7) 512) (.box (-5) (-5) 512)),by decide +kernel⟩

private theorem part2n43 : Verified (leaf row2 307600 500000 907350) (-3) (-1) 256 :=
  ⟨(.split (.box (-7) (-3) 512) (.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem part2n44 : Verified (leaf row2 307600 500000 907350) (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem part2n46 : Verified (leaf row2 307600 500000 907350) (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem part2n47 : Verified (leaf row2 307600 500000 907350) (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.box (-9) (-5) 2048)) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.box (-9) (-3) 2048) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem part2n48 : Verified (leaf row2 307600 500000 907350) (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.box (-3) (-5) 1024) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem part2n50 : Verified (leaf row2 307600 500000 907350) (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem part2n52 : Verified (leaf row2 307600 500000 907350) (-7) (-3) 2048 :=
  ⟨(.split (.box (-15) (-7) 4096) (.box (-15) (-5) 4096) (.box (-13) (-7) 4096) (.box (-13) (-5) 4096)),by decide +kernel⟩

private theorem part2n53 : Verified (leaf row2 307600 500000 907350) (-7) (-1) 2048 :=
  ⟨(.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)),by decide +kernel⟩

private theorem part2n55 : Verified (leaf row2 307600 500000 907350) (-11) (-7) 4096 :=
  ⟨(.split (.box (-23) (-15) 8192) (.box (-23) (-13) 8192) (.box (-21) (-15) 8192) (.box (-21) (-13) 8192)),by decide +kernel⟩

private theorem part2n56 : Verified (leaf row2 307600 500000 907350) (-11) (-5) 4096 :=
  ⟨(.split (.box (-23) (-11) 8192) (.box (-23) (-9) 8192) (.box (-21) (-11) 8192) (.box (-21) (-9) 8192)),by decide +kernel⟩

private theorem part2n57 : Verified (leaf row2 307600 500000 907350) (-9) (-7) 4096 :=
  ⟨(.split (.box (-19) (-15) 8192) (.box (-19) (-13) 8192) (.box (-17) (-15) 8192) (.box (-17) (-13) 8192)),by decide +kernel⟩

private theorem part2n58 : Verified (leaf row2 307600 500000 907350) (-9) (-5) 4096 :=
  ⟨(.split (.box (-19) (-11) 8192) (.split (.box (-39) (-19) 16384) (.box (-39) (-17) 16384) (.box (-37) (-19) 16384) (.box (-37) (-17) 16384)) (.split (.box (-35) (-23) 16384) (.box (-35) (-21) 16384) (.box (-33) (-23) 16384) (.box (-33) (-21) 16384)) (.split (.box (-35) (-19) 16384) (.box (-35) (-17) 16384) (.box (-33) (-19) 16384) (.box (-33) (-17) 16384))),by decide +kernel⟩

private theorem part2n54 : Verified (leaf row2 307600 500000 907350) (-5) (-3) 2048 :=
  branch (-5) (-3) 2048 part2n55 part2n56 part2n57 part2n58

private theorem part2n60 : Verified (leaf row2 307600 500000 907350) (-11) (-3) 4096 :=
  ⟨(.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.box (-21) (-7) 8192) (.box (-21) (-5) 8192)),by decide +kernel⟩

private theorem part2n61 : Verified (leaf row2 307600 500000 907350) (-11) (-1) 4096 :=
  ⟨(.box (-11) (-1) 4096),by decide +kernel⟩

private theorem part2n63 : Verified (leaf row2 307600 500000 907350) (-19) (-7) 8192 :=
  ⟨(.split (.box (-39) (-15) 16384) (.box (-39) (-13) 16384) (.box (-37) (-15) 16384) (.box (-37) (-13) 16384)),by decide +kernel⟩

private theorem part2n64 : Verified (leaf row2 307600 500000 907350) (-19) (-5) 8192 :=
  ⟨(.box (-19) (-5) 8192),by decide +kernel⟩

private theorem part2n65 : Verified (leaf row2 307600 500000 907350) (-17) (-7) 8192 :=
  ⟨(.split (.box (-35) (-15) 16384) (.box (-35) (-13) 16384) (.split (.box (-67) (-31) 32768) (.box (-67) (-29) 32768) (.box (-65) (-31) 32768) (.box (-65) (-29) 32768)) (.split (.box (-67) (-27) 32768) (.box (-67) (-25) 32768) (.box (-65) (-27) 32768) (.box (-65) (-25) 32768))),by decide +kernel⟩

private theorem part2n66 : Verified (leaf row2 307600 500000 907350) (-17) (-5) 8192 :=
  ⟨(.split (.box (-35) (-11) 16384) (.box (-35) (-9) 16384) (.box (-33) (-11) 16384) (.box (-33) (-9) 16384)),by decide +kernel⟩

private theorem part2n62 : Verified (leaf row2 307600 500000 907350) (-9) (-3) 4096 :=
  branch (-9) (-3) 4096 part2n63 part2n64 part2n65 part2n66

private theorem part2n67 : Verified (leaf row2 307600 500000 907350) (-9) (-1) 4096 :=
  ⟨(.split (.box (-19) (-3) 8192) (.box (-19) (-1) 8192) (.box (-17) (-3) 8192) (.box (-17) (-1) 8192)),by decide +kernel⟩

private theorem part2n59 : Verified (leaf row2 307600 500000 907350) (-5) (-1) 2048 :=
  branch (-5) (-1) 2048 part2n60 part2n61 part2n62 part2n67

private theorem part2n51 : Verified (leaf row2 307600 500000 907350) (-3) (-1) 1024 :=
  branch (-3) (-1) 1024 part2n52 part2n53 part2n54 part2n59

private theorem part2n68 : Verified (leaf row2 307600 500000 907350) (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.split (.box (-7) (-11) 4096) (.box (-7) (-9) 4096) (.box (-5) (-11) 4096) (.box (-5) (-9) 4096)) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem part2n71 : Verified (leaf row2 307600 500000 907350) (-7) (-7) 4096 :=
  ⟨(.split (.box (-15) (-15) 8192) (.box (-15) (-13) 8192) (.box (-13) (-15) 8192) (.box (-13) (-13) 8192)),by decide +kernel⟩

private theorem part2n72 : Verified (leaf row2 307600 500000 907350) (-7) (-5) 4096 :=
  ⟨(.split (.split (.box (-31) (-23) 16384) (.box (-31) (-21) 16384) (.box (-29) (-23) 16384) (.box (-29) (-21) 16384)) (.split (.box (-31) (-19) 16384) (.split (.box (-63) (-35) 32768) (.box (-63) (-33) 32768) (.box (-61) (-35) 32768) (.box (-61) (-33) 32768)) (.box (-29) (-19) 16384) (.box (-29) (-17) 16384)) (.box (-13) (-11) 8192) (.box (-13) (-9) 8192)),by decide +kernel⟩

private theorem part2n73 : Verified (leaf row2 307600 500000 907350) (-5) (-7) 4096 :=
  ⟨(.box (-5) (-7) 4096),by decide +kernel⟩

private theorem part2n74 : Verified (leaf row2 307600 500000 907350) (-5) (-5) 4096 :=
  ⟨(.split (.box (-11) (-11) 8192) (.box (-11) (-9) 8192) (.box (-9) (-11) 8192) (.box (-9) (-9) 8192)),by decide +kernel⟩

private theorem part2n70 : Verified (leaf row2 307600 500000 907350) (-3) (-3) 2048 :=
  branch (-3) (-3) 2048 part2n71 part2n72 part2n73 part2n74

private theorem part2n78 : Verified (leaf row2 307600 500000 907350) (-31) (-15) 16384 :=
  ⟨(.split (.box (-63) (-31) 32768) (.box (-63) (-29) 32768) (.box (-61) (-31) 32768) (.box (-61) (-29) 32768)),by decide +kernel⟩

private theorem part2n79 : Verified (leaf row2 307600 500000 907350) (-31) (-13) 16384 :=
  ⟨(.split (.box (-63) (-27) 32768) (.box (-63) (-25) 32768) (.box (-61) (-27) 32768) (.box (-61) (-25) 32768)),by decide +kernel⟩

private theorem part2n80 : Verified (leaf row2 307600 500000 907350) (-29) (-15) 16384 :=
  ⟨(.split (.box (-59) (-31) 32768) (.box (-59) (-29) 32768) (.box (-57) (-31) 32768) (.box (-57) (-29) 32768)),by decide +kernel⟩

private theorem part2n81 : Verified (leaf row2 307600 500000 907350) (-29) (-13) 16384 :=
  ⟨(.split (.box (-59) (-27) 32768) (.split (.box (-119) (-51) 65536) (.box (-119) (-49) 65536) (.box (-117) (-51) 65536) (.box (-117) (-49) 65536)) (.box (-57) (-27) 32768) (.box (-57) (-25) 32768)),by decide +kernel⟩

private theorem part2n77 : Verified (leaf row2 307600 500000 907350) (-15) (-7) 8192 :=
  branch (-15) (-7) 8192 part2n78 part2n79 part2n80 part2n81

private theorem part2n83 : Verified (leaf row2 307600 500000 907350) (-31) (-11) 16384 :=
  ⟨(.split (.box (-63) (-23) 32768) (.box (-63) (-21) 32768) (.split (.box (-123) (-47) 65536) (.box (-123) (-45) 65536) (.box (-121) (-47) 65536) (.box (-121) (-45) 65536)) (.split (.box (-123) (-43) 65536) (.box (-123) (-41) 65536) (.box (-121) (-43) 65536) (.box (-121) (-41) 65536))),by decide +kernel⟩

private theorem part2n84 : Verified (leaf row2 307600 500000 907350) (-31) (-9) 16384 :=
  ⟨(.split (.box (-63) (-19) 32768) (.box (-63) (-17) 32768) (.box (-61) (-19) 32768) (.box (-61) (-17) 32768)),by decide +kernel⟩

private theorem part2n86 : Verified (leaf row2 307600 500000 907350) (-59) (-23) 32768 :=
  ⟨(.split (.box (-119) (-47) 65536) (.box (-119) (-45) 65536) (.box (-117) (-47) 65536) (.box (-117) (-45) 65536)),by decide +kernel⟩

private theorem part2n87 : Verified (leaf row2 307600 500000 907350) (-59) (-21) 32768 :=
  ⟨(.split (.box (-119) (-43) 65536) (.box (-119) (-41) 65536) (.box (-117) (-43) 65536) (.box (-117) (-41) 65536)),by decide +kernel⟩

private theorem part2n88 : Verified (leaf row2 307600 500000 907350) (-57) (-23) 32768 :=
  ⟨(.split (.box (-115) (-47) 65536) (.box (-115) (-45) 65536) (.box (-113) (-47) 65536) (.box (-113) (-45) 65536)),by decide +kernel⟩

private theorem part2n89 : Verified (leaf row2 307600 500000 907350) (-57) (-21) 32768 :=
  ⟨(.split (.box (-115) (-43) 65536) (.box (-115) (-41) 65536) (.box (-113) (-43) 65536) (.box (-113) (-41) 65536)),by decide +kernel⟩

private theorem part2n85 : Verified (leaf row2 307600 500000 907350) (-29) (-11) 16384 :=
  branch (-29) (-11) 16384 part2n86 part2n87 part2n88 part2n89

private theorem part2n91 : Verified (leaf row2 307600 500000 907350) (-59) (-19) 32768 :=
  ⟨(.split (.box (-119) (-39) 65536) (.box (-119) (-37) 65536) (.box (-117) (-39) 65536) (.box (-117) (-37) 65536)),by decide +kernel⟩

private theorem part2n92 : Verified (leaf row2 307600 500000 907350) (-59) (-17) 32768 :=
  ⟨(.split (.box (-119) (-35) 65536) (.box (-119) (-33) 65536) (.box (-117) (-35) 65536) (.box (-117) (-33) 65536)),by decide +kernel⟩

private theorem part2n93 : Verified (leaf row2 307600 500000 907350) (-57) (-19) 32768 :=
  ⟨(.split (.box (-115) (-39) 65536) (.split (.box (-231) (-75) 131072) (.box (-231) (-73) 131072) (.box (-229) (-75) 131072) (.box (-229) (-73) 131072)) (.split (.box (-227) (-79) 131072) (.box (-227) (-77) 131072) (.box (-225) (-79) 131072) (.box (-225) (-77) 131072)) (.split (.box (-227) (-75) 131072) (.box (-227) (-73) 131072) (.box (-225) (-75) 131072) (.box (-225) (-73) 131072))),by decide +kernel⟩

private theorem part2n94 : Verified (leaf row2 307600 500000 907350) (-57) (-17) 32768 :=
  ⟨(.split (.split (.box (-231) (-71) 131072) (.box (-231) (-69) 131072) (.box (-229) (-71) 131072) (.box (-229) (-69) 131072)) (.box (-115) (-33) 65536) (.split (.box (-227) (-71) 131072) (.box (-227) (-69) 131072) (.box (-225) (-71) 131072) (.box (-225) (-69) 131072)) (.split (.box (-227) (-67) 131072) (.box (-227) (-65) 131072) (.box (-225) (-67) 131072) (.box (-225) (-65) 131072))),by decide +kernel⟩

private theorem part2n90 : Verified (leaf row2 307600 500000 907350) (-29) (-9) 16384 :=
  branch (-29) (-9) 16384 part2n91 part2n92 part2n93 part2n94

private theorem part2n82 : Verified (leaf row2 307600 500000 907350) (-15) (-5) 8192 :=
  branch (-15) (-5) 8192 part2n83 part2n84 part2n85 part2n90

private theorem part2n95 : Verified (leaf row2 307600 500000 907350) (-13) (-7) 8192 :=
  ⟨(.split (.box (-27) (-15) 16384) (.split (.box (-55) (-27) 32768) (.box (-55) (-25) 32768) (.box (-53) (-27) 32768) (.box (-53) (-25) 32768)) (.box (-25) (-15) 16384) (.box (-25) (-13) 16384)),by decide +kernel⟩

private theorem part2n97 : Verified (leaf row2 307600 500000 907350) (-27) (-11) 16384 :=
  ⟨(.split (.box (-55) (-23) 32768) (.split (.box (-111) (-43) 65536) (.box (-111) (-41) 65536) (.box (-109) (-43) 65536) (.box (-109) (-41) 65536)) (.box (-53) (-23) 32768) (.box (-53) (-21) 32768)),by decide +kernel⟩

private theorem part2n99 : Verified (leaf row2 307600 500000 907350) (-55) (-19) 32768 :=
  ⟨(.split (.box (-111) (-39) 65536) (.split (.box (-223) (-75) 131072) (.box (-223) (-73) 131072) (.box (-221) (-75) 131072) (.box (-221) (-73) 131072)) (.box (-109) (-39) 65536) (.box (-109) (-37) 65536)),by decide +kernel⟩

private theorem part2n100 : Verified (leaf row2 307600 500000 907350) (-55) (-17) 32768 :=
  ⟨(.split (.split (.box (-223) (-71) 131072) (.box (-223) (-69) 131072) (.box (-221) (-71) 131072) (.box (-221) (-69) 131072)) (.split (.box (-223) (-67) 131072) (.box (-223) (-65) 131072) (.box (-221) (-67) 131072) (.box (-221) (-65) 131072)) (.box (-109) (-35) 65536) (.split (.box (-219) (-67) 131072) (.box (-219) (-65) 131072) (.box (-217) (-67) 131072) (.box (-217) (-65) 131072))),by decide +kernel⟩

private theorem part2n101 : Verified (leaf row2 307600 500000 907350) (-53) (-19) 32768 :=
  ⟨(.box (-53) (-19) 32768),by decide +kernel⟩

private theorem part2n102 : Verified (leaf row2 307600 500000 907350) (-53) (-17) 32768 :=
  ⟨(.split (.box (-107) (-35) 65536) (.box (-107) (-33) 65536) (.box (-105) (-35) 65536) (.box (-105) (-33) 65536)),by decide +kernel⟩

private theorem part2n98 : Verified (leaf row2 307600 500000 907350) (-27) (-9) 16384 :=
  branch (-27) (-9) 16384 part2n99 part2n100 part2n101 part2n102

private theorem part2n103 : Verified (leaf row2 307600 500000 907350) (-25) (-11) 16384 :=
  ⟨(.box (-25) (-11) 16384),by decide +kernel⟩

private theorem part2n104 : Verified (leaf row2 307600 500000 907350) (-25) (-9) 16384 :=
  ⟨(.split (.box (-51) (-19) 32768) (.box (-51) (-17) 32768) (.box (-49) (-19) 32768) (.box (-49) (-17) 32768)),by decide +kernel⟩

private theorem part2n96 : Verified (leaf row2 307600 500000 907350) (-13) (-5) 8192 :=
  branch (-13) (-5) 8192 part2n97 part2n98 part2n103 part2n104

private theorem part2n76 : Verified (leaf row2 307600 500000 907350) (-7) (-3) 4096 :=
  branch (-7) (-3) 4096 part2n77 part2n82 part2n95 part2n96

private theorem part2n107 : Verified (leaf row2 307600 500000 907350) (-31) (-7) 16384 :=
  ⟨(.box (-31) (-7) 16384),by decide +kernel⟩

private theorem part2n108 : Verified (leaf row2 307600 500000 907350) (-31) (-5) 16384 :=
  ⟨(.box (-31) (-5) 16384),by decide +kernel⟩

private theorem part2n109 : Verified (leaf row2 307600 500000 907350) (-29) (-7) 16384 :=
  ⟨(.split (.box (-59) (-15) 32768) (.box (-59) (-13) 32768) (.split (.box (-115) (-31) 65536) (.box (-115) (-29) 65536) (.split (.box (-227) (-63) 131072) (.box (-227) (-61) 131072) (.box (-225) (-63) 131072) (.box (-225) (-61) 131072)) (.box (-113) (-29) 65536)) (.split (.box (-115) (-27) 65536) (.box (-115) (-25) 65536) (.box (-113) (-27) 65536) (.box (-113) (-25) 65536))),by decide +kernel⟩

private theorem part2n110 : Verified (leaf row2 307600 500000 907350) (-29) (-5) 16384 :=
  ⟨(.split (.box (-59) (-11) 32768) (.box (-59) (-9) 32768) (.box (-57) (-11) 32768) (.box (-57) (-9) 32768)),by decide +kernel⟩

private theorem part2n106 : Verified (leaf row2 307600 500000 907350) (-15) (-3) 8192 :=
  branch (-15) (-3) 8192 part2n107 part2n108 part2n109 part2n110

private theorem part2n111 : Verified (leaf row2 307600 500000 907350) (-15) (-1) 8192 :=
  ⟨(.split (.box (-31) (-3) 16384) (.box (-31) (-1) 16384) (.box (-29) (-3) 16384) (.box (-29) (-1) 16384)),by decide +kernel⟩

private theorem part2n115 : Verified (leaf row2 307600 500000 907350) (-111) (-31) 65536 :=
  ⟨(.split (.box (-223) (-63) 131072) (.box (-223) (-61) 131072) (.box (-221) (-63) 131072) (.box (-221) (-61) 131072)),by decide +kernel⟩

private theorem part2n116 : Verified (leaf row2 307600 500000 907350) (-111) (-29) 65536 :=
  ⟨(.split (.box (-223) (-59) 131072) (.box (-223) (-57) 131072) (.box (-221) (-59) 131072) (.box (-221) (-57) 131072)),by decide +kernel⟩

private theorem part2n117 : Verified (leaf row2 307600 500000 907350) (-109) (-31) 65536 :=
  ⟨(.split (.box (-219) (-63) 131072) (.box (-219) (-61) 131072) (.box (-217) (-63) 131072) (.box (-217) (-61) 131072)),by decide +kernel⟩

private theorem part2n118 : Verified (leaf row2 307600 500000 907350) (-109) (-29) 65536 :=
  ⟨(.split (.box (-219) (-59) 131072) (.box (-219) (-57) 131072) (.box (-217) (-59) 131072) (.box (-217) (-57) 131072)),by decide +kernel⟩

private theorem part2n114 : Verified (leaf row2 307600 500000 907350) (-55) (-15) 32768 :=
  branch (-55) (-15) 32768 part2n115 part2n116 part2n117 part2n118

private theorem part2n119 : Verified (leaf row2 307600 500000 907350) (-55) (-13) 32768 :=
  ⟨(.split (.box (-111) (-27) 65536) (.box (-111) (-25) 65536) (.split (.box (-219) (-55) 131072) (.box (-219) (-53) 131072) (.box (-217) (-55) 131072) (.box (-217) (-53) 131072)) (.box (-109) (-25) 65536)),by decide +kernel⟩

private theorem part2n120 : Verified (leaf row2 307600 500000 907350) (-53) (-15) 32768 :=
  ⟨(.split (.split (.box (-215) (-63) 131072) (.box (-215) (-61) 131072) (.box (-213) (-63) 131072) (.box (-213) (-61) 131072)) (.split (.box (-215) (-59) 131072) (.box (-215) (-57) 131072) (.box (-213) (-59) 131072) (.box (-213) (-57) 131072)) (.box (-105) (-31) 65536) (.box (-105) (-29) 65536)),by decide +kernel⟩

private theorem part2n121 : Verified (leaf row2 307600 500000 907350) (-53) (-13) 32768 :=
  ⟨(.split (.box (-107) (-27) 65536) (.box (-107) (-25) 65536) (.box (-105) (-27) 65536) (.box (-105) (-25) 65536)),by decide +kernel⟩

private theorem part2n113 : Verified (leaf row2 307600 500000 907350) (-27) (-7) 16384 :=
  branch (-27) (-7) 16384 part2n114 part2n119 part2n120 part2n121

private theorem part2n122 : Verified (leaf row2 307600 500000 907350) (-27) (-5) 16384 :=
  ⟨(.split (.split (.box (-111) (-23) 65536) (.box (-111) (-21) 65536) (.box (-109) (-23) 65536) (.box (-109) (-21) 65536)) (.box (-55) (-9) 32768) (.split (.box (-107) (-23) 65536) (.box (-107) (-21) 65536) (.box (-105) (-23) 65536) (.box (-105) (-21) 65536)) (.split (.box (-107) (-19) 65536) (.box (-107) (-17) 65536) (.box (-105) (-19) 65536) (.box (-105) (-17) 65536))),by decide +kernel⟩

private theorem part2n123 : Verified (leaf row2 307600 500000 907350) (-25) (-7) 16384 :=
  ⟨(.split (.box (-51) (-15) 32768) (.split (.box (-103) (-27) 65536) (.box (-103) (-25) 65536) (.box (-101) (-27) 65536) (.box (-101) (-25) 65536)) (.box (-49) (-15) 32768) (.box (-49) (-13) 32768)),by decide +kernel⟩

private theorem part2n124 : Verified (leaf row2 307600 500000 907350) (-25) (-5) 16384 :=
  ⟨(.split (.split (.box (-103) (-23) 65536) (.box (-103) (-21) 65536) (.box (-101) (-23) 65536) (.box (-101) (-21) 65536)) (.split (.box (-103) (-19) 65536) (.box (-103) (-17) 65536) (.box (-101) (-19) 65536) (.box (-101) (-17) 65536)) (.box (-49) (-11) 32768) (.split (.box (-99) (-19) 65536) (.box (-99) (-17) 65536) (.box (-97) (-19) 65536) (.box (-97) (-17) 65536))),by decide +kernel⟩

private theorem part2n112 : Verified (leaf row2 307600 500000 907350) (-13) (-3) 8192 :=
  branch (-13) (-3) 8192 part2n113 part2n122 part2n123 part2n124

private theorem part2n126 : Verified (leaf row2 307600 500000 907350) (-27) (-3) 16384 :=
  ⟨(.split (.box (-55) (-7) 32768) (.box (-55) (-5) 32768) (.split (.box (-107) (-15) 65536) (.box (-107) (-13) 65536) (.box (-105) (-15) 65536) (.box (-105) (-13) 65536)) (.box (-53) (-5) 32768)),by decide +kernel⟩

private theorem part2n127 : Verified (leaf row2 307600 500000 907350) (-27) (-1) 16384 :=
  ⟨(.split (.box (-55) (-3) 32768) (.box (-55) (-1) 32768) (.box (-53) (-3) 32768) (.box (-53) (-1) 32768)),by decide +kernel⟩

private theorem part2n128 : Verified (leaf row2 307600 500000 907350) (-25) (-3) 16384 :=
  ⟨(.split (.split (.box (-103) (-15) 65536) (.box (-103) (-13) 65536) (.box (-101) (-15) 65536) (.box (-101) (-13) 65536)) (.split (.box (-103) (-11) 65536) (.box (-103) (-9) 65536) (.box (-101) (-11) 65536) (.box (-101) (-9) 65536)) (.split (.box (-99) (-15) 65536) (.box (-99) (-13) 65536) (.box (-97) (-15) 65536) (.box (-97) (-13) 65536)) (.box (-49) (-5) 32768)),by decide +kernel⟩

private theorem part2n129 : Verified (leaf row2 307600 500000 907350) (-25) (-1) 16384 :=
  ⟨(.split (.box (-51) (-3) 32768) (.box (-51) (-1) 32768) (.split (.box (-99) (-7) 65536) (.box (-99) (-5) 65536) (.box (-97) (-7) 65536) (.box (-97) (-5) 65536)) (.box (-49) (-1) 32768)),by decide +kernel⟩

private theorem part2n125 : Verified (leaf row2 307600 500000 907350) (-13) (-1) 8192 :=
  branch (-13) (-1) 8192 part2n126 part2n127 part2n128 part2n129

private theorem part2n105 : Verified (leaf row2 307600 500000 907350) (-7) (-1) 4096 :=
  branch (-7) (-1) 4096 part2n106 part2n111 part2n112 part2n125

private theorem part2n130 : Verified (leaf row2 307600 500000 907350) (-5) (-3) 4096 :=
  ⟨(.split (.box (-11) (-7) 8192) (.split (.box (-23) (-11) 16384) (.box (-23) (-9) 16384) (.box (-21) (-11) 16384) (.box (-21) (-9) 16384)) (.box (-9) (-7) 8192) (.box (-9) (-5) 8192)),by decide +kernel⟩

private theorem part2n132 : Verified (leaf row2 307600 500000 907350) (-11) (-3) 8192 :=
  ⟨(.split (.box (-23) (-7) 16384) (.split (.box (-47) (-11) 32768) (.box (-47) (-9) 32768) (.box (-45) (-11) 32768) (.box (-45) (-9) 32768)) (.box (-21) (-7) 16384) (.box (-21) (-5) 16384)),by decide +kernel⟩

private theorem part2n134 : Verified (leaf row2 307600 500000 907350) (-23) (-3) 16384 :=
  ⟨(.split (.box (-47) (-7) 32768) (.split (.box (-95) (-11) 65536) (.box (-95) (-9) 65536) (.box (-93) (-11) 65536) (.box (-93) (-9) 65536)) (.box (-45) (-7) 32768) (.box (-45) (-5) 32768)),by decide +kernel⟩

private theorem part2n135 : Verified (leaf row2 307600 500000 907350) (-23) (-1) 16384 :=
  ⟨(.split (.box (-47) (-3) 32768) (.box (-47) (-1) 32768) (.box (-45) (-3) 32768) (.box (-45) (-1) 32768)),by decide +kernel⟩

private theorem part2n136 : Verified (leaf row2 307600 500000 907350) (-21) (-3) 16384 :=
  ⟨(.box (-21) (-3) 16384),by decide +kernel⟩

private theorem part2n137 : Verified (leaf row2 307600 500000 907350) (-21) (-1) 16384 :=
  ⟨(.split (.box (-43) (-3) 32768) (.box (-43) (-1) 32768) (.box (-41) (-3) 32768) (.box (-41) (-1) 32768)),by decide +kernel⟩

private theorem part2n133 : Verified (leaf row2 307600 500000 907350) (-11) (-1) 8192 :=
  branch (-11) (-1) 8192 part2n134 part2n135 part2n136 part2n137

private theorem part2n138 : Verified (leaf row2 307600 500000 907350) (-9) (-3) 8192 :=
  ⟨(.box (-9) (-3) 8192),by decide +kernel⟩

private theorem part2n139 : Verified (leaf row2 307600 500000 907350) (-9) (-1) 8192 :=
  ⟨(.split (.box (-19) (-3) 16384) (.box (-19) (-1) 16384) (.box (-17) (-3) 16384) (.box (-17) (-1) 16384)),by decide +kernel⟩

private theorem part2n131 : Verified (leaf row2 307600 500000 907350) (-5) (-1) 4096 :=
  branch (-5) (-1) 4096 part2n132 part2n133 part2n138 part2n139

private theorem part2n75 : Verified (leaf row2 307600 500000 907350) (-3) (-1) 2048 :=
  branch (-3) (-1) 2048 part2n76 part2n105 part2n130 part2n131

private theorem part2n140 : Verified (leaf row2 307600 500000 907350) (-1) (-3) 2048 :=
  ⟨(.split (.box (-3) (-7) 4096) (.box (-3) (-5) 4096) (.box (-1) (-7) 4096) (.box (-1) (-5) 4096)),by decide +kernel⟩

private theorem part2n141 : Verified (leaf row2 307600 500000 907350) (-1) (-1) 2048 :=
  ⟨(.split (.box (-3) (-3) 4096) (.split (.box (-7) (-3) 8192) (.box (-7) (-1) 8192) (.box (-5) (-3) 8192) (.box (-5) (-1) 8192)) (.box (-1) (-3) 4096) (.box (-1) (-1) 4096)),by decide +kernel⟩

private theorem part2n69 : Verified (leaf row2 307600 500000 907350) (-1) (-1) 1024 :=
  branch (-1) (-1) 1024 part2n70 part2n75 part2n140 part2n141

private theorem part2n49 : Verified (leaf row2 307600 500000 907350) (-1) (-1) 512 :=
  branch (-1) (-1) 512 part2n50 part2n51 part2n68 part2n69

private theorem part2n45 : Verified (leaf row2 307600 500000 907350) (-1) (-1) 256 :=
  branch (-1) (-1) 256 part2n46 part2n47 part2n48 part2n49

private theorem part2n41 : Verified (leaf row2 307600 500000 907350) (-1) (-1) 128 :=
  branch (-1) (-1) 128 part2n42 part2n43 part2n44 part2n45

private theorem part2n37 : Verified (leaf row2 307600 500000 907350) (-1) (-1) 64 :=
  branch (-1) (-1) 64 part2n38 part2n39 part2n40 part2n41

private theorem part2n29 : Verified (leaf row2 307600 500000 907350) (-1) (-1) 32 :=
  branch (-1) (-1) 32 part2n30 part2n31 part2n36 part2n37

private theorem part2n21 : Verified (leaf row2 307600 500000 907350) (-1) (-1) 16 :=
  branch (-1) (-1) 16 part2n22 part2n23 part2n28 part2n29

private theorem part2n9 : Verified (leaf row2 307600 500000 907350) (-1) (-1) 8 :=
  branch (-1) (-1) 8 part2n10 part2n11 part2n20 part2n21

private theorem part2n5 : Verified (leaf row2 307600 500000 907350) (-1) (-1) 4 :=
  branch (-1) (-1) 4 part2n6 part2n7 part2n8 part2n9

private theorem part2n1 : Verified (leaf row2 307600 500000 907350) (-1) (-1) 2 :=
  branch (-1) (-1) 2 part2n2 part2n3 part2n4 part2n5

private theorem part2n143 : Verified (leaf row2 307600 500000 907350) (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem part2n144 : Verified (leaf row2 307600 500000 907350) (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem part2n146 : Verified (leaf row2 307600 500000 907350) (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.box (-11) 1 32) (.box (-11) 3 32) (.split (.box (-19) 1 64) (.box (-19) 3 64) (.box (-17) 1 64) (.box (-17) 3 64)) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem part2n147 : Verified (leaf row2 307600 500000 907350) (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem part2n150 : Verified (leaf row2 307600 500000 907350) (-7) 1 32 :=
  ⟨(.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.split (.box (-27) 5 128) (.box (-27) 7 128) (.box (-25) 5 128) (.box (-25) 7 128))),by decide +kernel⟩

private theorem part2n151 : Verified (leaf row2 307600 500000 907350) (-7) 3 32 :=
  ⟨(.split (.box (-15) 5 64) (.box (-15) 7 64) (.split (.box (-27) 9 128) (.box (-27) 11 128) (.box (-25) 9 128) (.box (-25) 11 128)) (.box (-13) 7 64)),by decide +kernel⟩

private theorem part2n153 : Verified (leaf row2 307600 500000 907350) (-11) 1 64 :=
  ⟨(.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)),by decide +kernel⟩

private theorem part2n154 : Verified (leaf row2 307600 500000 907350) (-11) 3 64 :=
  ⟨(.split (.box (-23) 5 128) (.box (-23) 7 128) (.box (-21) 5 128) (.box (-21) 7 128)),by decide +kernel⟩

private theorem part2n155 : Verified (leaf row2 307600 500000 907350) (-9) 1 64 :=
  ⟨(.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)),by decide +kernel⟩

private theorem part2n156 : Verified (leaf row2 307600 500000 907350) (-9) 3 64 :=
  ⟨(.split (.box (-19) 5 128) (.box (-19) 7 128) (.box (-17) 5 128) (.box (-17) 7 128)),by decide +kernel⟩

private theorem part2n152 : Verified (leaf row2 307600 500000 907350) (-5) 1 32 :=
  branch (-5) 1 32 part2n153 part2n154 part2n155 part2n156

private theorem part2n157 : Verified (leaf row2 307600 500000 907350) (-5) 3 32 :=
  ⟨(.split (.split (.box (-23) 9 128) (.box (-23) 11 128) (.box (-21) 9 128) (.box (-21) 11 128)) (.box (-11) 7 64) (.split (.box (-19) 9 128) (.box (-19) 11 128) (.box (-17) 9 128) (.box (-17) 11 128)) (.split (.box (-19) 13 128) (.box (-19) 15 128) (.box (-17) 13 128) (.box (-17) 15 128))),by decide +kernel⟩

private theorem part2n149 : Verified (leaf row2 307600 500000 907350) (-3) 1 16 :=
  branch (-3) 1 16 part2n150 part2n151 part2n152 part2n157

private theorem part2n158 : Verified (leaf row2 307600 500000 907350) (-3) 3 16 :=
  ⟨(.split (.box (-7) 5 32) (.box (-7) 7 32) (.split (.box (-11) 9 64) (.box (-11) 11 64) (.box (-9) 9 64) (.box (-9) 11 64)) (.box (-5) 7 32)),by decide +kernel⟩

private theorem part2n161 : Verified (leaf row2 307600 500000 907350) (-7) 1 64 :=
  ⟨(.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)),by decide +kernel⟩

private theorem part2n162 : Verified (leaf row2 307600 500000 907350) (-7) 3 64 :=
  ⟨(.split (.box (-15) 5 128) (.box (-15) 7 128) (.box (-13) 5 128) (.box (-13) 7 128)),by decide +kernel⟩

private theorem part2n163 : Verified (leaf row2 307600 500000 907350) (-5) 1 64 :=
  ⟨(.split (.box (-11) 1 128) (.box (-11) 3 128) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))),by decide +kernel⟩

private theorem part2n164 : Verified (leaf row2 307600 500000 907350) (-5) 3 64 :=
  ⟨(.split (.box (-11) 5 128) (.box (-11) 7 128) (.split (.box (-19) 9 256) (.box (-19) 11 256) (.box (-17) 9 256) (.box (-17) 11 256)) (.box (-9) 7 128)),by decide +kernel⟩

private theorem part2n160 : Verified (leaf row2 307600 500000 907350) (-3) 1 32 :=
  branch (-3) 1 32 part2n161 part2n162 part2n163 part2n164

private theorem part2n166 : Verified (leaf row2 307600 500000 907350) (-7) 5 64 :=
  ⟨(.split (.box (-15) 9 128) (.box (-15) 11 128) (.box (-13) 9 128) (.box (-13) 11 128)),by decide +kernel⟩

private theorem part2n167 : Verified (leaf row2 307600 500000 907350) (-7) 7 64 :=
  ⟨(.split (.box (-15) 13 128) (.box (-15) 15 128) (.box (-13) 13 128) (.box (-13) 15 128)),by decide +kernel⟩

private theorem part2n168 : Verified (leaf row2 307600 500000 907350) (-5) 5 64 :=
  ⟨(.split (.box (-11) 9 128) (.box (-11) 11 128) (.box (-9) 9 128) (.box (-9) 11 128)),by decide +kernel⟩

private theorem part2n169 : Verified (leaf row2 307600 500000 907350) (-5) 7 64 :=
  ⟨(.split (.box (-11) 13 128) (.box (-11) 15 128) (.box (-9) 13 128) (.box (-9) 15 128)),by decide +kernel⟩

private theorem part2n165 : Verified (leaf row2 307600 500000 907350) (-3) 3 32 :=
  branch (-3) 3 32 part2n166 part2n167 part2n168 part2n169

private theorem part2n172 : Verified (leaf row2 307600 500000 907350) (-7) 1 128 :=
  ⟨(.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)),by decide +kernel⟩

private theorem part2n173 : Verified (leaf row2 307600 500000 907350) (-7) 3 128 :=
  ⟨(.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)),by decide +kernel⟩

private theorem part2n175 : Verified (leaf row2 307600 500000 907350) (-11) 1 256 :=
  ⟨(.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)),by decide +kernel⟩

private theorem part2n176 : Verified (leaf row2 307600 500000 907350) (-11) 3 256 :=
  ⟨(.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)),by decide +kernel⟩

private theorem part2n178 : Verified (leaf row2 307600 500000 907350) (-19) 1 512 :=
  ⟨(.box (-19) 1 512),by decide +kernel⟩

private theorem part2n179 : Verified (leaf row2 307600 500000 907350) (-19) 3 512 :=
  ⟨(.split (.box (-39) 5 1024) (.box (-39) 7 1024) (.box (-37) 5 1024) (.box (-37) 7 1024)),by decide +kernel⟩

private theorem part2n180 : Verified (leaf row2 307600 500000 907350) (-17) 1 512 :=
  ⟨(.split (.box (-35) 1 1024) (.box (-35) 3 1024) (.box (-33) 1 1024) (.box (-33) 3 1024)),by decide +kernel⟩

private theorem part2n182 : Verified (leaf row2 307600 500000 907350) (-35) 5 1024 :=
  ⟨(.box (-35) 5 1024),by decide +kernel⟩

private theorem part2n183 : Verified (leaf row2 307600 500000 907350) (-35) 7 1024 :=
  ⟨(.split (.box (-71) 13 2048) (.box (-71) 15 2048) (.box (-69) 13 2048) (.box (-69) 15 2048)),by decide +kernel⟩

private theorem part2n184 : Verified (leaf row2 307600 500000 907350) (-33) 5 1024 :=
  ⟨(.split (.box (-67) 9 2048) (.box (-67) 11 2048) (.box (-65) 9 2048) (.split (.box (-131) 21 4096) (.box (-131) 23 4096) (.box (-129) 21 4096) (.box (-129) 23 4096))),by decide +kernel⟩

private theorem part2n185 : Verified (leaf row2 307600 500000 907350) (-33) 7 1024 :=
  ⟨(.split (.box (-67) 13 2048) (.box (-67) 15 2048) (.split (.box (-131) 25 4096) (.box (-131) 27 4096) (.box (-129) 25 4096) (.box (-129) 27 4096)) (.split (.box (-131) 29 4096) (.box (-131) 31 4096) (.box (-129) 29 4096) (.box (-129) 31 4096))),by decide +kernel⟩

private theorem part2n181 : Verified (leaf row2 307600 500000 907350) (-17) 3 512 :=
  branch (-17) 3 512 part2n182 part2n183 part2n184 part2n185

private theorem part2n177 : Verified (leaf row2 307600 500000 907350) (-9) 1 256 :=
  branch (-9) 1 256 part2n178 part2n179 part2n180 part2n181

private theorem part2n186 : Verified (leaf row2 307600 500000 907350) (-9) 3 256 :=
  ⟨(.split (.split (.box (-39) 9 1024) (.box (-39) 11 1024) (.box (-37) 9 1024) (.box (-37) 11 1024)) (.box (-19) 7 512) (.split (.box (-35) 9 1024) (.box (-35) 11 1024) (.split (.box (-67) 17 2048) (.box (-67) 19 2048) (.box (-65) 17 2048) (.box (-65) 19 2048)) (.box (-33) 11 1024)) (.box (-17) 7 512)),by decide +kernel⟩

private theorem part2n174 : Verified (leaf row2 307600 500000 907350) (-5) 1 128 :=
  branch (-5) 1 128 part2n175 part2n176 part2n177 part2n186

private theorem part2n187 : Verified (leaf row2 307600 500000 907350) (-5) 3 128 :=
  ⟨(.split (.split (.box (-23) 9 512) (.box (-23) 11 512) (.box (-21) 9 512) (.box (-21) 11 512)) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.box (-9) 7 256)),by decide +kernel⟩

private theorem part2n171 : Verified (leaf row2 307600 500000 907350) (-3) 1 64 :=
  branch (-3) 1 64 part2n172 part2n173 part2n174 part2n187

private theorem part2n189 : Verified (leaf row2 307600 500000 907350) (-7) 5 128 :=
  ⟨(.split (.box (-15) 9 256) (.box (-15) 11 256) (.box (-13) 9 256) (.box (-13) 11 256)),by decide +kernel⟩

private theorem part2n190 : Verified (leaf row2 307600 500000 907350) (-7) 7 128 :=
  ⟨(.split (.box (-15) 13 256) (.box (-15) 15 256) (.box (-13) 13 256) (.box (-13) 15 256)),by decide +kernel⟩

private theorem part2n191 : Verified (leaf row2 307600 500000 907350) (-5) 5 128 :=
  ⟨(.split (.box (-11) 9 256) (.box (-11) 11 256) (.box (-9) 9 256) (.box (-9) 11 256)),by decide +kernel⟩

private theorem part2n192 : Verified (leaf row2 307600 500000 907350) (-5) 7 128 :=
  ⟨(.split (.box (-11) 13 256) (.box (-11) 15 256) (.box (-9) 13 256) (.box (-9) 15 256)),by decide +kernel⟩

private theorem part2n188 : Verified (leaf row2 307600 500000 907350) (-3) 3 64 :=
  branch (-3) 3 64 part2n189 part2n190 part2n191 part2n192

private theorem part2n196 : Verified (leaf row2 307600 500000 907350) (-15) 1 512 :=
  ⟨(.split (.box (-31) 1 1024) (.box (-31) 3 1024) (.box (-29) 1 1024) (.box (-29) 3 1024)),by decide +kernel⟩

private theorem part2n199 : Verified (leaf row2 307600 500000 907350) (-63) 9 2048 :=
  ⟨(.box (-63) 9 2048),by decide +kernel⟩

private theorem part2n200 : Verified (leaf row2 307600 500000 907350) (-63) 11 2048 :=
  ⟨(.split (.box (-127) 21 4096) (.box (-127) 23 4096) (.box (-125) 21 4096) (.split (.box (-251) 45 8192) (.box (-251) 47 8192) (.box (-249) 45 8192) (.box (-249) 47 8192))),by decide +kernel⟩

private theorem part2n201 : Verified (leaf row2 307600 500000 907350) (-61) 9 2048 :=
  ⟨(.box (-61) 9 2048),by decide +kernel⟩

private theorem part2n202 : Verified (leaf row2 307600 500000 907350) (-61) 11 2048 :=
  ⟨(.split (.box (-123) 21 4096) (.split (.box (-247) 45 8192) (.box (-247) 47 8192) (.box (-245) 45 8192) (.box (-245) 47 8192)) (.box (-121) 21 4096) (.split (.box (-243) 45 8192) (.box (-243) 47 8192) (.box (-241) 45 8192) (.box (-241) 47 8192))),by decide +kernel⟩

private theorem part2n198 : Verified (leaf row2 307600 500000 907350) (-31) 5 1024 :=
  branch (-31) 5 1024 part2n199 part2n200 part2n201 part2n202

private theorem part2n205 : Verified (leaf row2 307600 500000 907350) (-127) 25 4096 :=
  ⟨(.split (.box (-255) 49 8192) (.box (-255) 51 8192) (.box (-253) 49 8192) (.box (-253) 51 8192)),by decide +kernel⟩

private theorem part2n206 : Verified (leaf row2 307600 500000 907350) (-127) 27 4096 :=
  ⟨(.split (.box (-255) 53 8192) (.box (-255) 55 8192) (.box (-253) 53 8192) (.box (-253) 55 8192)),by decide +kernel⟩

private theorem part2n208 : Verified (leaf row2 307600 500000 907350) (-251) 49 8192 :=
  ⟨(.box (-251) 49 8192),by decide +kernel⟩

private theorem part2n209 : Verified (leaf row2 307600 500000 907350) (-251) 51 8192 :=
  ⟨(.split (.box (-503) 101 16384) (.box (-503) 103 16384) (.box (-501) 101 16384) (.box (-501) 103 16384)),by decide +kernel⟩

private theorem part2n210 : Verified (leaf row2 307600 500000 907350) (-249) 49 8192 :=
  ⟨(.split (.box (-499) 97 16384) (.box (-499) 99 16384) (.box (-497) 97 16384) (.box (-497) 99 16384)),by decide +kernel⟩

private theorem part2n212 : Verified (leaf row2 307600 500000 907350) (-499) 101 16384 :=
  ⟨(.split (.box (-999) 201 32768) (.box (-999) 203 32768) (.box (-997) 201 32768) (.box (-997) 203 32768)),by decide +kernel⟩

private theorem part2n213 : Verified (leaf row2 307600 500000 907350) (-499) 103 16384 :=
  ⟨(.split (.box (-999) 205 32768) (.box (-999) 207 32768) (.box (-997) 205 32768) (.box (-997) 207 32768)),by decide +kernel⟩

private theorem part2n214 : Verified (leaf row2 307600 500000 907350) (-497) 101 16384 :=
  ⟨(.split (.box (-995) 201 32768) (.box (-995) 203 32768) (.box (-993) 201 32768) (.split (.box (-1987) 405 65536) (.box (-1987) 407 65536) (.box (-1985) 405 65536) (.box (-1985) 407 65536))),by decide +kernel⟩

private theorem part2n216 : Verified (leaf row2 307600 500000 907350) (-995) 205 32768 :=
  ⟨(.split (.box (-1991) 409 65536) (.box (-1991) 411 65536) (.box (-1989) 409 65536) (.box (-1989) 411 65536)),by decide +kernel⟩

private theorem part2n217 : Verified (leaf row2 307600 500000 907350) (-995) 207 32768 :=
  ⟨(.split (.box (-1991) 413 65536) (.box (-1991) 415 65536) (.box (-1989) 413 65536) (.box (-1989) 415 65536)),by decide +kernel⟩

private theorem part2n218 : Verified (leaf row2 307600 500000 907350) (-993) 205 32768 :=
  ⟨(.split (.box (-1987) 409 65536) (.split (.box (-3975) 821 131072) (.box (-3975) 823 131072) (.box (-3973) 821 131072) (.box (-3973) 823 131072)) (.box (-1985) 409 65536) (.split (.box (-3971) 821 131072) (.box (-3971) 823 131072) (.box (-3969) 821 131072) (.box (-3969) 823 131072))),by decide +kernel⟩

private theorem part2n219 : Verified (leaf row2 307600 500000 907350) (-993) 207 32768 :=
  ⟨(.split (.box (-1987) 413 65536) (.box (-1987) 415 65536) (.split (.box (-3971) 825 131072) (.box (-3971) 827 131072) (.box (-3969) 825 131072) (.box (-3969) 827 131072)) (.box (-1985) 415 65536)),by decide +kernel⟩

private theorem part2n215 : Verified (leaf row2 307600 500000 907350) (-497) 103 16384 :=
  branch (-497) 103 16384 part2n216 part2n217 part2n218 part2n219

private theorem part2n211 : Verified (leaf row2 307600 500000 907350) (-249) 51 8192 :=
  branch (-249) 51 8192 part2n212 part2n213 part2n214 part2n215

private theorem part2n207 : Verified (leaf row2 307600 500000 907350) (-125) 25 4096 :=
  branch (-125) 25 4096 part2n208 part2n209 part2n210 part2n211

private theorem part2n221 : Verified (leaf row2 307600 500000 907350) (-251) 53 8192 :=
  ⟨(.split (.box (-503) 105 16384) (.box (-503) 107 16384) (.box (-501) 105 16384) (.box (-501) 107 16384)),by decide +kernel⟩

private theorem part2n222 : Verified (leaf row2 307600 500000 907350) (-251) 55 8192 :=
  ⟨(.box (-251) 55 8192),by decide +kernel⟩

private theorem part2n223 : Verified (leaf row2 307600 500000 907350) (-249) 53 8192 :=
  ⟨(.split (.split (.box (-999) 209 32768) (.box (-999) 211 32768) (.box (-997) 209 32768) (.box (-997) 211 32768)) (.box (-499) 107 16384) (.split (.box (-995) 209 32768) (.box (-995) 211 32768) (.box (-993) 209 32768) (.box (-993) 211 32768)) (.box (-497) 107 16384)),by decide +kernel⟩

private theorem part2n224 : Verified (leaf row2 307600 500000 907350) (-249) 55 8192 :=
  ⟨(.box (-249) 55 8192),by decide +kernel⟩

private theorem part2n220 : Verified (leaf row2 307600 500000 907350) (-125) 27 4096 :=
  branch (-125) 27 4096 part2n221 part2n222 part2n223 part2n224

private theorem part2n204 : Verified (leaf row2 307600 500000 907350) (-63) 13 2048 :=
  branch (-63) 13 2048 part2n205 part2n206 part2n207 part2n220

private theorem part2n225 : Verified (leaf row2 307600 500000 907350) (-63) 15 2048 :=
  ⟨(.split (.box (-127) 29 4096) (.box (-127) 31 4096) (.box (-125) 29 4096) (.box (-125) 31 4096)),by decide +kernel⟩

private theorem part2n228 : Verified (leaf row2 307600 500000 907350) (-247) 49 8192 :=
  ⟨(.split (.box (-495) 97 16384) (.box (-495) 99 16384) (.box (-493) 97 16384) (.box (-493) 99 16384)),by decide +kernel⟩

private theorem part2n230 : Verified (leaf row2 307600 500000 907350) (-495) 101 16384 :=
  ⟨(.split (.box (-991) 201 32768) (.split (.box (-1983) 405 65536) (.box (-1983) 407 65536) (.box (-1981) 405 65536) (.box (-1981) 407 65536)) (.box (-989) 201 32768) (.split (.box (-1979) 405 65536) (.box (-1979) 407 65536) (.box (-1977) 405 65536) (.box (-1977) 407 65536))),by decide +kernel⟩

private theorem part2n233 : Verified (leaf row2 307600 500000 907350) (-1983) 409 65536 :=
  ⟨(.split (.box (-3967) 817 131072) (.box (-3967) 819 131072) (.box (-3965) 817 131072) (.box (-3965) 819 131072)),by decide +kernel⟩

private theorem part2n235 : Verified (leaf row2 307600 500000 907350) (-3967) 821 131072 :=
  ⟨(.split (.box (-7935) 1641 262144) (.box (-7935) 1643 262144) (.box (-7933) 1641 262144) (.box (-7933) 1643 262144)),by decide +kernel⟩

private theorem part2n236 : Verified (leaf row2 307600 500000 907350) (-3967) 823 131072 :=
  ⟨(.split (.box (-7935) 1645 262144) (.box (-7935) 1647 262144) (.box (-7933) 1645 262144) (.box (-7933) 1647 262144)),by decide +kernel⟩

private theorem part2n237 : Verified (leaf row2 307600 500000 907350) (-3965) 821 131072 :=
  ⟨(.split (.box (-7931) 1641 262144) (.box (-7931) 1643 262144) (.box (-7929) 1641 262144) (.box (-7929) 1643 262144)),by decide +kernel⟩

private theorem part2n238 : Verified (leaf row2 307600 500000 907350) (-3965) 823 131072 :=
  ⟨(.split (.box (-7931) 1645 262144) (.box (-7931) 1647 262144) (.box (-7929) 1645 262144) (.box (-7929) 1647 262144)),by decide +kernel⟩

private theorem part2n234 : Verified (leaf row2 307600 500000 907350) (-1983) 411 65536 :=
  branch (-1983) 411 65536 part2n235 part2n236 part2n237 part2n238

private theorem part2n239 : Verified (leaf row2 307600 500000 907350) (-1981) 409 65536 :=
  ⟨(.split (.box (-3963) 817 131072) (.box (-3963) 819 131072) (.box (-3961) 817 131072) (.box (-3961) 819 131072)),by decide +kernel⟩

private theorem part2n240 : Verified (leaf row2 307600 500000 907350) (-1981) 411 65536 :=
  ⟨(.split (.split (.box (-7927) 1641 262144) (.box (-7927) 1643 262144) (.box (-7925) 1641 262144) (.box (-7925) 1643 262144)) (.split (.box (-7927) 1645 262144) (.box (-7927) 1647 262144) (.box (-7925) 1645 262144) (.box (-7925) 1647 262144)) (.box (-3961) 821 131072) (.box (-3961) 823 131072)),by decide +kernel⟩

private theorem part2n232 : Verified (leaf row2 307600 500000 907350) (-991) 205 32768 :=
  branch (-991) 205 32768 part2n233 part2n234 part2n239 part2n240

private theorem part2n241 : Verified (leaf row2 307600 500000 907350) (-991) 207 32768 :=
  ⟨(.split (.split (.box (-3967) 825 131072) (.box (-3967) 827 131072) (.split (.box (-7931) 1649 262144) (.box (-7931) 1651 262144) (.box (-7929) 1649 262144) (.box (-7929) 1651 262144)) (.box (-3965) 827 131072)) (.box (-1983) 415 65536) (.split (.box (-3963) 825 131072) (.box (-3963) 827 131072) (.box (-3961) 825 131072) (.box (-3961) 827 131072)) (.box (-1981) 415 65536)),by decide +kernel⟩

private theorem part2n242 : Verified (leaf row2 307600 500000 907350) (-989) 205 32768 :=
  ⟨(.split (.box (-1979) 409 65536) (.split (.box (-3959) 821 131072) (.box (-3959) 823 131072) (.box (-3957) 821 131072) (.box (-3957) 823 131072)) (.box (-1977) 409 65536) (.box (-1977) 411 65536)),by decide +kernel⟩

private theorem part2n243 : Verified (leaf row2 307600 500000 907350) (-989) 207 32768 :=
  ⟨(.split (.box (-1979) 413 65536) (.box (-1979) 415 65536) (.box (-1977) 413 65536) (.box (-1977) 415 65536)),by decide +kernel⟩

private theorem part2n231 : Verified (leaf row2 307600 500000 907350) (-495) 103 16384 :=
  branch (-495) 103 16384 part2n232 part2n241 part2n242 part2n243

private theorem part2n244 : Verified (leaf row2 307600 500000 907350) (-493) 101 16384 :=
  ⟨(.split (.box (-987) 201 32768) (.box (-987) 203 32768) (.box (-985) 201 32768) (.box (-985) 203 32768)),by decide +kernel⟩

private theorem part2n245 : Verified (leaf row2 307600 500000 907350) (-493) 103 16384 :=
  ⟨(.split (.box (-987) 205 32768) (.box (-987) 207 32768) (.box (-985) 205 32768) (.box (-985) 207 32768)),by decide +kernel⟩

private theorem part2n229 : Verified (leaf row2 307600 500000 907350) (-247) 51 8192 :=
  branch (-247) 51 8192 part2n230 part2n231 part2n244 part2n245

private theorem part2n246 : Verified (leaf row2 307600 500000 907350) (-245) 49 8192 :=
  ⟨(.split (.box (-491) 97 16384) (.box (-491) 99 16384) (.box (-489) 97 16384) (.box (-489) 99 16384)),by decide +kernel⟩

private theorem part2n247 : Verified (leaf row2 307600 500000 907350) (-245) 51 8192 :=
  ⟨(.split (.box (-491) 101 16384) (.box (-491) 103 16384) (.box (-489) 101 16384) (.box (-489) 103 16384)),by decide +kernel⟩

private theorem part2n227 : Verified (leaf row2 307600 500000 907350) (-123) 25 4096 :=
  branch (-123) 25 4096 part2n228 part2n229 part2n246 part2n247

private theorem part2n249 : Verified (leaf row2 307600 500000 907350) (-247) 53 8192 :=
  ⟨(.split (.split (.box (-991) 209 32768) (.box (-991) 211 32768) (.box (-989) 209 32768) (.box (-989) 211 32768)) (.box (-495) 107 16384) (.split (.box (-987) 209 32768) (.box (-987) 211 32768) (.box (-985) 209 32768) (.box (-985) 211 32768)) (.box (-493) 107 16384)),by decide +kernel⟩

private theorem part2n250 : Verified (leaf row2 307600 500000 907350) (-247) 55 8192 :=
  ⟨(.box (-247) 55 8192),by decide +kernel⟩

private theorem part2n251 : Verified (leaf row2 307600 500000 907350) (-245) 53 8192 :=
  ⟨(.split (.box (-491) 105 16384) (.box (-491) 107 16384) (.box (-489) 105 16384) (.box (-489) 107 16384)),by decide +kernel⟩

private theorem part2n252 : Verified (leaf row2 307600 500000 907350) (-245) 55 8192 :=
  ⟨(.box (-245) 55 8192),by decide +kernel⟩

private theorem part2n248 : Verified (leaf row2 307600 500000 907350) (-123) 27 4096 :=
  branch (-123) 27 4096 part2n249 part2n250 part2n251 part2n252

private theorem part2n253 : Verified (leaf row2 307600 500000 907350) (-121) 25 4096 :=
  ⟨(.split (.box (-243) 49 8192) (.box (-243) 51 8192) (.box (-241) 49 8192) (.box (-241) 51 8192)),by decide +kernel⟩

private theorem part2n254 : Verified (leaf row2 307600 500000 907350) (-121) 27 4096 :=
  ⟨(.split (.box (-243) 53 8192) (.box (-243) 55 8192) (.box (-241) 53 8192) (.box (-241) 55 8192)),by decide +kernel⟩

private theorem part2n226 : Verified (leaf row2 307600 500000 907350) (-61) 13 2048 :=
  branch (-61) 13 2048 part2n227 part2n248 part2n253 part2n254

private theorem part2n255 : Verified (leaf row2 307600 500000 907350) (-61) 15 2048 :=
  ⟨(.split (.box (-123) 29 4096) (.box (-123) 31 4096) (.box (-121) 29 4096) (.box (-121) 31 4096)),by decide +kernel⟩

private theorem part2n203 : Verified (leaf row2 307600 500000 907350) (-31) 7 1024 :=
  branch (-31) 7 1024 part2n204 part2n225 part2n226 part2n255

private theorem part2n256 : Verified (leaf row2 307600 500000 907350) (-29) 5 1024 :=
  ⟨(.split (.box (-59) 9 2048) (.split (.box (-119) 21 4096) (.box (-119) 23 4096) (.box (-117) 21 4096) (.box (-117) 23 4096)) (.box (-57) 9 2048) (.box (-57) 11 2048)),by decide +kernel⟩

private theorem part2n257 : Verified (leaf row2 307600 500000 907350) (-29) 7 1024 :=
  ⟨(.split (.split (.box (-119) 25 4096) (.box (-119) 27 4096) (.box (-117) 25 4096) (.box (-117) 27 4096)) (.box (-59) 15 2048) (.box (-57) 13 2048) (.box (-57) 15 2048)),by decide +kernel⟩

private theorem part2n197 : Verified (leaf row2 307600 500000 907350) (-15) 3 512 :=
  branch (-15) 3 512 part2n198 part2n203 part2n256 part2n257

private theorem part2n258 : Verified (leaf row2 307600 500000 907350) (-13) 1 512 :=
  ⟨(.split (.box (-27) 1 1024) (.box (-27) 3 1024) (.box (-25) 1 1024) (.box (-25) 3 1024)),by decide +kernel⟩

private theorem part2n259 : Verified (leaf row2 307600 500000 907350) (-13) 3 512 :=
  ⟨(.split (.split (.box (-55) 9 2048) (.box (-55) 11 2048) (.box (-53) 9 2048) (.box (-53) 11 2048)) (.split (.box (-55) 13 2048) (.box (-55) 15 2048) (.box (-53) 13 2048) (.box (-53) 15 2048)) (.box (-25) 5 1024) (.box (-25) 7 1024)),by decide +kernel⟩

private theorem part2n195 : Verified (leaf row2 307600 500000 907350) (-7) 1 256 :=
  branch (-7) 1 256 part2n196 part2n197 part2n258 part2n259

private theorem part2n260 : Verified (leaf row2 307600 500000 907350) (-7) 3 256 :=
  ⟨(.split (.split (.split (.box (-63) 17 2048) (.box (-63) 19 2048) (.box (-61) 17 2048) (.box (-61) 19 2048)) (.box (-31) 11 1024) (.box (-29) 9 1024) (.box (-29) 11 1024)) (.box (-15) 7 512) (.split (.box (-27) 9 1024) (.box (-27) 11 1024) (.box (-25) 9 1024) (.box (-25) 11 1024)) (.box (-13) 7 512)),by decide +kernel⟩

private theorem part2n261 : Verified (leaf row2 307600 500000 907350) (-5) 1 256 :=
  ⟨(.split (.box (-11) 1 512) (.split (.box (-23) 5 1024) (.box (-23) 7 1024) (.box (-21) 5 1024) (.box (-21) 7 1024)) (.box (-9) 1 512) (.box (-9) 3 512)),by decide +kernel⟩

private theorem part2n262 : Verified (leaf row2 307600 500000 907350) (-5) 3 256 :=
  ⟨(.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512)),by decide +kernel⟩

private theorem part2n194 : Verified (leaf row2 307600 500000 907350) (-3) 1 128 :=
  branch (-3) 1 128 part2n195 part2n260 part2n261 part2n262

private theorem part2n263 : Verified (leaf row2 307600 500000 907350) (-3) 3 128 :=
  ⟨(.split (.box (-7) 5 256) (.box (-7) 7 256) (.box (-5) 5 256) (.box (-5) 7 256)),by decide +kernel⟩

private theorem part2n265 : Verified (leaf row2 307600 500000 907350) (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.box (-7) 3 512) (.box (-5) 1 512) (.box (-5) 3 512)),by decide +kernel⟩

private theorem part2n266 : Verified (leaf row2 307600 500000 907350) (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem part2n268 : Verified (leaf row2 307600 500000 907350) (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem part2n269 : Verified (leaf row2 307600 500000 907350) (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem part2n271 : Verified (leaf row2 307600 500000 907350) (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem part2n272 : Verified (leaf row2 307600 500000 907350) (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem part2n275 : Verified (leaf row2 307600 500000 907350) (-7) 1 4096 :=
  ⟨(.split (.box (-15) 1 8192) (.box (-15) 3 8192) (.split (.box (-27) 1 16384) (.box (-27) 3 16384) (.split (.box (-51) 1 32768) (.box (-51) 3 32768) (.box (-49) 1 32768) (.box (-49) 3 32768)) (.box (-25) 3 16384)) (.split (.box (-27) 5 16384) (.box (-27) 7 16384) (.box (-25) 5 16384) (.box (-25) 7 16384))),by decide +kernel⟩

private theorem part2n276 : Verified (leaf row2 307600 500000 907350) (-7) 3 4096 :=
  ⟨(.split (.box (-15) 5 8192) (.box (-15) 7 8192) (.box (-13) 5 8192) (.box (-13) 7 8192)),by decide +kernel⟩

private theorem part2n279 : Verified (leaf row2 307600 500000 907350) (-23) 1 16384 :=
  ⟨(.split (.box (-47) 1 32768) (.box (-47) 3 32768) (.box (-45) 1 32768) (.box (-45) 3 32768)),by decide +kernel⟩

private theorem part2n280 : Verified (leaf row2 307600 500000 907350) (-23) 3 16384 :=
  ⟨(.split (.box (-47) 5 32768) (.box (-47) 7 32768) (.box (-45) 5 32768) (.box (-45) 7 32768)),by decide +kernel⟩

private theorem part2n281 : Verified (leaf row2 307600 500000 907350) (-21) 1 16384 :=
  ⟨(.split (.box (-43) 1 32768) (.box (-43) 3 32768) (.box (-41) 1 32768) (.box (-41) 3 32768)),by decide +kernel⟩

private theorem part2n282 : Verified (leaf row2 307600 500000 907350) (-21) 3 16384 :=
  ⟨(.split (.box (-43) 5 32768) (.box (-43) 7 32768) (.box (-41) 5 32768) (.box (-41) 7 32768)),by decide +kernel⟩

private theorem part2n278 : Verified (leaf row2 307600 500000 907350) (-11) 1 8192 :=
  branch (-11) 1 8192 part2n279 part2n280 part2n281 part2n282

private theorem part2n283 : Verified (leaf row2 307600 500000 907350) (-11) 3 8192 :=
  ⟨(.split (.split (.box (-47) 9 32768) (.box (-47) 11 32768) (.box (-45) 9 32768) (.box (-45) 11 32768)) (.box (-23) 7 16384) (.split (.box (-43) 9 32768) (.box (-43) 11 32768) (.box (-41) 9 32768) (.box (-41) 11 32768)) (.split (.box (-43) 13 32768) (.box (-43) 15 32768) (.box (-41) 13 32768) (.box (-41) 15 32768))),by decide +kernel⟩

private theorem part2n284 : Verified (leaf row2 307600 500000 907350) (-9) 1 8192 :=
  ⟨(.split (.box (-19) 1 16384) (.split (.box (-39) 5 32768) (.box (-39) 7 32768) (.box (-37) 5 32768) (.box (-37) 7 32768)) (.box (-17) 1 16384) (.box (-17) 3 16384)),by decide +kernel⟩

private theorem part2n285 : Verified (leaf row2 307600 500000 907350) (-9) 3 8192 :=
  ⟨(.split (.split (.box (-39) 9 32768) (.box (-39) 11 32768) (.box (-37) 9 32768) (.box (-37) 11 32768)) (.split (.box (-39) 13 32768) (.box (-39) 15 32768) (.box (-37) 13 32768) (.box (-37) 15 32768)) (.box (-17) 5 16384) (.split (.box (-35) 13 32768) (.box (-35) 15 32768) (.box (-33) 13 32768) (.box (-33) 15 32768))),by decide +kernel⟩

private theorem part2n277 : Verified (leaf row2 307600 500000 907350) (-5) 1 4096 :=
  branch (-5) 1 4096 part2n278 part2n283 part2n284 part2n285

private theorem part2n287 : Verified (leaf row2 307600 500000 907350) (-11) 5 8192 :=
  ⟨(.split (.box (-23) 9 16384) (.box (-23) 11 16384) (.split (.box (-43) 17 32768) (.box (-43) 19 32768) (.box (-41) 17 32768) (.box (-41) 19 32768)) (.box (-21) 11 16384)),by decide +kernel⟩

private theorem part2n288 : Verified (leaf row2 307600 500000 907350) (-11) 7 8192 :=
  ⟨(.split (.box (-23) 13 16384) (.box (-23) 15 16384) (.box (-21) 13 16384) (.box (-21) 15 16384)),by decide +kernel⟩

private theorem part2n290 : Verified (leaf row2 307600 500000 907350) (-19) 9 16384 :=
  ⟨(.split (.box (-39) 17 32768) (.box (-39) 19 32768) (.box (-37) 17 32768) (.box (-37) 19 32768)),by decide +kernel⟩

private theorem part2n291 : Verified (leaf row2 307600 500000 907350) (-19) 11 16384 :=
  ⟨(.split (.box (-39) 21 32768) (.box (-39) 23 32768) (.box (-37) 21 32768) (.box (-37) 23 32768)),by decide +kernel⟩

private theorem part2n292 : Verified (leaf row2 307600 500000 907350) (-17) 9 16384 :=
  ⟨(.split (.box (-35) 17 32768) (.box (-35) 19 32768) (.box (-33) 17 32768) (.box (-33) 19 32768)),by decide +kernel⟩

private theorem part2n293 : Verified (leaf row2 307600 500000 907350) (-17) 11 16384 :=
  ⟨(.split (.box (-35) 21 32768) (.box (-35) 23 32768) (.box (-33) 21 32768) (.box (-33) 23 32768)),by decide +kernel⟩

private theorem part2n289 : Verified (leaf row2 307600 500000 907350) (-9) 5 8192 :=
  branch (-9) 5 8192 part2n290 part2n291 part2n292 part2n293

private theorem part2n294 : Verified (leaf row2 307600 500000 907350) (-9) 7 8192 :=
  ⟨(.split (.split (.box (-39) 25 32768) (.box (-39) 27 32768) (.box (-37) 25 32768) (.box (-37) 27 32768)) (.box (-19) 15 16384) (.split (.box (-35) 25 32768) (.box (-35) 27 32768) (.box (-33) 25 32768) (.box (-33) 27 32768)) (.split (.box (-35) 29 32768) (.box (-35) 31 32768) (.box (-33) 29 32768) (.box (-33) 31 32768))),by decide +kernel⟩

private theorem part2n286 : Verified (leaf row2 307600 500000 907350) (-5) 3 4096 :=
  branch (-5) 3 4096 part2n287 part2n288 part2n289 part2n294

private theorem part2n274 : Verified (leaf row2 307600 500000 907350) (-3) 1 2048 :=
  branch (-3) 1 2048 part2n275 part2n276 part2n277 part2n286

private theorem part2n296 : Verified (leaf row2 307600 500000 907350) (-7) 5 4096 :=
  ⟨(.box (-7) 5 4096),by decide +kernel⟩

private theorem part2n297 : Verified (leaf row2 307600 500000 907350) (-7) 7 4096 :=
  ⟨(.box (-7) 7 4096),by decide +kernel⟩

private theorem part2n298 : Verified (leaf row2 307600 500000 907350) (-5) 5 4096 :=
  ⟨(.split (.box (-11) 9 8192) (.box (-11) 11 8192) (.split (.box (-19) 17 16384) (.box (-19) 19 16384) (.split (.box (-35) 33 32768) (.box (-35) 35 32768) (.box (-33) 33 32768) (.box (-33) 35 32768)) (.box (-17) 19 16384)) (.split (.box (-19) 21 16384) (.box (-19) 23 16384) (.box (-17) 21 16384) (.box (-17) 23 16384))),by decide +kernel⟩

private theorem part2n299 : Verified (leaf row2 307600 500000 907350) (-5) 7 4096 :=
  ⟨(.split (.box (-11) 13 8192) (.box (-11) 15 8192) (.box (-9) 13 8192) (.box (-9) 15 8192)),by decide +kernel⟩

private theorem part2n295 : Verified (leaf row2 307600 500000 907350) (-3) 3 2048 :=
  branch (-3) 3 2048 part2n296 part2n297 part2n298 part2n299

private theorem part2n301 : Verified (leaf row2 307600 500000 907350) (-3) 1 4096 :=
  ⟨(.split (.box (-7) 1 8192) (.split (.box (-15) 5 16384) (.box (-15) 7 16384) (.box (-13) 5 16384) (.box (-13) 7 16384)) (.box (-5) 1 8192) (.box (-5) 3 8192)),by decide +kernel⟩

private theorem part2n303 : Verified (leaf row2 307600 500000 907350) (-7) 5 8192 :=
  ⟨(.split (.box (-15) 9 16384) (.split (.box (-31) 21 32768) (.box (-31) 23 32768) (.box (-29) 21 32768) (.box (-29) 23 32768)) (.box (-13) 9 16384) (.box (-13) 11 16384)),by decide +kernel⟩

private theorem part2n305 : Verified (leaf row2 307600 500000 907350) (-15) 13 16384 :=
  ⟨(.split (.box (-31) 25 32768) (.box (-31) 27 32768) (.box (-29) 25 32768) (.box (-29) 27 32768)),by decide +kernel⟩

private theorem part2n306 : Verified (leaf row2 307600 500000 907350) (-15) 15 16384 :=
  ⟨(.split (.box (-31) 29 32768) (.box (-31) 31 32768) (.box (-29) 29 32768) (.split (.box (-59) 61 65536) (.box (-59) 63 65536) (.box (-57) 61 65536) (.box (-57) 63 65536))),by decide +kernel⟩

private theorem part2n307 : Verified (leaf row2 307600 500000 907350) (-13) 13 16384 :=
  ⟨(.box (-13) 13 16384),by decide +kernel⟩

private theorem part2n308 : Verified (leaf row2 307600 500000 907350) (-13) 15 16384 :=
  ⟨(.split (.box (-27) 29 32768) (.box (-27) 31 32768) (.box (-25) 29 32768) (.box (-25) 31 32768)),by decide +kernel⟩

private theorem part2n304 : Verified (leaf row2 307600 500000 907350) (-7) 7 8192 :=
  branch (-7) 7 8192 part2n305 part2n306 part2n307 part2n308

private theorem part2n309 : Verified (leaf row2 307600 500000 907350) (-5) 5 8192 :=
  ⟨(.box (-5) 5 8192),by decide +kernel⟩

private theorem part2n310 : Verified (leaf row2 307600 500000 907350) (-5) 7 8192 :=
  ⟨(.split (.box (-11) 13 16384) (.box (-11) 15 16384) (.box (-9) 13 16384) (.box (-9) 15 16384)),by decide +kernel⟩

private theorem part2n302 : Verified (leaf row2 307600 500000 907350) (-3) 3 4096 :=
  branch (-3) 3 4096 part2n303 part2n304 part2n309 part2n310

private theorem part2n311 : Verified (leaf row2 307600 500000 907350) (-1) 1 4096 :=
  ⟨(.box (-1) 1 4096),by decide +kernel⟩

private theorem part2n312 : Verified (leaf row2 307600 500000 907350) (-1) 3 4096 :=
  ⟨(.split (.box (-3) 5 8192) (.box (-3) 7 8192) (.box (-1) 5 8192) (.box (-1) 7 8192)),by decide +kernel⟩

private theorem part2n300 : Verified (leaf row2 307600 500000 907350) (-1) 1 2048 :=
  branch (-1) 1 2048 part2n301 part2n302 part2n311 part2n312

private theorem part2n316 : Verified (leaf row2 307600 500000 907350) (-15) 17 16384 :=
  ⟨(.split (.split (.box (-63) 65 65536) (.box (-63) 67 65536) (.box (-61) 65 65536) (.box (-61) 67 65536)) (.split (.box (-63) 69 65536) (.box (-63) 71 65536) (.box (-61) 69 65536) (.box (-61) 71 65536)) (.split (.box (-59) 65 65536) (.box (-59) 67 65536) (.box (-57) 65 65536) (.box (-57) 67 65536)) (.box (-29) 35 32768)),by decide +kernel⟩

private theorem part2n317 : Verified (leaf row2 307600 500000 907350) (-15) 19 16384 :=
  ⟨(.split (.box (-31) 37 32768) (.box (-31) 39 32768) (.split (.box (-59) 73 65536) (.box (-59) 75 65536) (.box (-57) 73 65536) (.box (-57) 75 65536)) (.split (.box (-59) 77 65536) (.box (-59) 79 65536) (.box (-57) 77 65536) (.box (-57) 79 65536))),by decide +kernel⟩

private theorem part2n318 : Verified (leaf row2 307600 500000 907350) (-13) 17 16384 :=
  ⟨(.split (.box (-27) 33 32768) (.split (.box (-55) 69 65536) (.box (-55) 71 65536) (.box (-53) 69 65536) (.box (-53) 71 65536)) (.box (-25) 33 32768) (.box (-25) 35 32768)),by decide +kernel⟩

private theorem part2n320 : Verified (leaf row2 307600 500000 907350) (-27) 37 32768 :=
  ⟨(.split (.box (-55) 73 65536) (.box (-55) 75 65536) (.box (-53) 73 65536) (.box (-53) 75 65536)),by decide +kernel⟩

private theorem part2n321 : Verified (leaf row2 307600 500000 907350) (-27) 39 32768 :=
  ⟨(.split (.box (-55) 77 65536) (.box (-55) 79 65536) (.box (-53) 77 65536) (.box (-53) 79 65536)),by decide +kernel⟩

private theorem part2n322 : Verified (leaf row2 307600 500000 907350) (-25) 37 32768 :=
  ⟨(.split (.box (-51) 73 65536) (.box (-51) 75 65536) (.box (-49) 73 65536) (.box (-49) 75 65536)),by decide +kernel⟩

private theorem part2n323 : Verified (leaf row2 307600 500000 907350) (-25) 39 32768 :=
  ⟨(.split (.box (-51) 77 65536) (.box (-51) 79 65536) (.box (-49) 77 65536) (.box (-49) 79 65536)),by decide +kernel⟩

private theorem part2n319 : Verified (leaf row2 307600 500000 907350) (-13) 19 16384 :=
  branch (-13) 19 16384 part2n320 part2n321 part2n322 part2n323

private theorem part2n315 : Verified (leaf row2 307600 500000 907350) (-7) 9 8192 :=
  branch (-7) 9 8192 part2n316 part2n317 part2n318 part2n319

private theorem part2n325 : Verified (leaf row2 307600 500000 907350) (-15) 21 16384 :=
  ⟨(.split (.box (-31) 41 32768) (.box (-31) 43 32768) (.split (.box (-59) 81 65536) (.box (-59) 83 65536) (.box (-57) 81 65536) (.box (-57) 83 65536)) (.box (-29) 43 32768)),by decide +kernel⟩

private theorem part2n326 : Verified (leaf row2 307600 500000 907350) (-15) 23 16384 :=
  ⟨(.split (.box (-31) 45 32768) (.box (-31) 47 32768) (.box (-29) 45 32768) (.box (-29) 47 32768)),by decide +kernel⟩

private theorem part2n328 : Verified (leaf row2 307600 500000 907350) (-27) 41 32768 :=
  ⟨(.split (.box (-55) 81 65536) (.box (-55) 83 65536) (.box (-53) 81 65536) (.split (.box (-107) 165 131072) (.box (-107) 167 131072) (.box (-105) 165 131072) (.box (-105) 167 131072))),by decide +kernel⟩

private theorem part2n329 : Verified (leaf row2 307600 500000 907350) (-27) 43 32768 :=
  ⟨(.split (.box (-55) 85 65536) (.box (-55) 87 65536) (.split (.box (-107) 169 131072) (.box (-107) 171 131072) (.box (-105) 169 131072) (.box (-105) 171 131072)) (.box (-53) 87 65536)),by decide +kernel⟩

private theorem part2n330 : Verified (leaf row2 307600 500000 907350) (-25) 41 32768 :=
  ⟨(.split (.box (-51) 81 65536) (.split (.box (-103) 165 131072) (.box (-103) 167 131072) (.box (-101) 165 131072) (.box (-101) 167 131072)) (.box (-49) 81 65536) (.box (-49) 83 65536)),by decide +kernel⟩

private theorem part2n331 : Verified (leaf row2 307600 500000 907350) (-25) 43 32768 :=
  ⟨(.split (.box (-51) 85 65536) (.split (.box (-103) 173 131072) (.box (-103) 175 131072) (.box (-101) 173 131072) (.box (-101) 175 131072)) (.split (.box (-99) 169 131072) (.box (-99) 171 131072) (.box (-97) 169 131072) (.box (-97) 171 131072)) (.split (.box (-99) 173 131072) (.box (-99) 175 131072) (.box (-97) 173 131072) (.box (-97) 175 131072))),by decide +kernel⟩

private theorem part2n327 : Verified (leaf row2 307600 500000 907350) (-13) 21 16384 :=
  branch (-13) 21 16384 part2n328 part2n329 part2n330 part2n331

private theorem part2n333 : Verified (leaf row2 307600 500000 907350) (-27) 45 32768 :=
  ⟨(.split (.box (-55) 89 65536) (.box (-55) 91 65536) (.box (-53) 89 65536) (.box (-53) 91 65536)),by decide +kernel⟩

private theorem part2n334 : Verified (leaf row2 307600 500000 907350) (-27) 47 32768 :=
  ⟨(.box (-27) 47 32768),by decide +kernel⟩

private theorem part2n336 : Verified (leaf row2 307600 500000 907350) (-51) 89 65536 :=
  ⟨(.split (.box (-103) 177 131072) (.box (-103) 179 131072) (.box (-101) 177 131072) (.box (-101) 179 131072)),by decide +kernel⟩

private theorem part2n337 : Verified (leaf row2 307600 500000 907350) (-51) 91 65536 :=
  ⟨(.split (.box (-103) 181 131072) (.box (-103) 183 131072) (.box (-101) 181 131072) (.box (-101) 183 131072)),by decide +kernel⟩

private theorem part2n338 : Verified (leaf row2 307600 500000 907350) (-49) 89 65536 :=
  ⟨(.split (.box (-99) 177 131072) (.box (-99) 179 131072) (.box (-97) 177 131072) (.box (-97) 179 131072)),by decide +kernel⟩

private theorem part2n339 : Verified (leaf row2 307600 500000 907350) (-49) 91 65536 :=
  ⟨(.split (.box (-99) 181 131072) (.box (-99) 183 131072) (.box (-97) 181 131072) (.box (-97) 183 131072)),by decide +kernel⟩

private theorem part2n335 : Verified (leaf row2 307600 500000 907350) (-25) 45 32768 :=
  branch (-25) 45 32768 part2n336 part2n337 part2n338 part2n339

private theorem part2n340 : Verified (leaf row2 307600 500000 907350) (-25) 47 32768 :=
  ⟨(.split (.box (-51) 93 65536) (.box (-51) 95 65536) (.split (.box (-99) 185 131072) (.box (-99) 187 131072) (.box (-97) 185 131072) (.box (-97) 187 131072)) (.split (.box (-99) 189 131072) (.box (-99) 191 131072) (.box (-97) 189 131072) (.box (-97) 191 131072))),by decide +kernel⟩

private theorem part2n332 : Verified (leaf row2 307600 500000 907350) (-13) 23 16384 :=
  branch (-13) 23 16384 part2n333 part2n334 part2n335 part2n340

private theorem part2n324 : Verified (leaf row2 307600 500000 907350) (-7) 11 8192 :=
  branch (-7) 11 8192 part2n325 part2n326 part2n327 part2n332

private theorem part2n341 : Verified (leaf row2 307600 500000 907350) (-5) 9 8192 :=
  ⟨(.split (.box (-11) 17 16384) (.split (.box (-23) 37 32768) (.box (-23) 39 32768) (.box (-21) 37 32768) (.box (-21) 39 32768)) (.box (-9) 17 16384) (.box (-9) 19 16384)),by decide +kernel⟩

private theorem part2n343 : Verified (leaf row2 307600 500000 907350) (-11) 21 16384 :=
  ⟨(.split (.split (.box (-47) 81 65536) (.box (-47) 83 65536) (.box (-45) 81 65536) (.box (-45) 83 65536)) (.split (.box (-47) 85 65536) (.box (-47) 87 65536) (.box (-45) 85 65536) (.box (-45) 87 65536)) (.box (-21) 41 32768) (.box (-21) 43 32768)),by decide +kernel⟩

private theorem part2n345 : Verified (leaf row2 307600 500000 907350) (-23) 45 32768 :=
  ⟨(.split (.split (.box (-95) 177 131072) (.box (-95) 179 131072) (.box (-93) 177 131072) (.box (-93) 179 131072)) (.split (.box (-95) 181 131072) (.box (-95) 183 131072) (.box (-93) 181 131072) (.box (-93) 183 131072)) (.box (-45) 89 65536) (.box (-45) 91 65536)),by decide +kernel⟩

private theorem part2n347 : Verified (leaf row2 307600 500000 907350) (-47) 93 65536 :=
  ⟨(.split (.box (-95) 185 131072) (.box (-95) 187 131072) (.box (-93) 185 131072) (.box (-93) 187 131072)),by decide +kernel⟩

private theorem part2n348 : Verified (leaf row2 307600 500000 907350) (-47) 95 65536 :=
  ⟨(.split (.box (-95) 189 131072) (.box (-95) 191 131072) (.box (-93) 189 131072) (.box (-93) 191 131072)),by decide +kernel⟩

private theorem part2n349 : Verified (leaf row2 307600 500000 907350) (-45) 93 65536 :=
  ⟨(.split (.box (-91) 185 131072) (.box (-91) 187 131072) (.box (-89) 185 131072) (.box (-89) 187 131072)),by decide +kernel⟩

private theorem part2n350 : Verified (leaf row2 307600 500000 907350) (-45) 95 65536 :=
  ⟨(.split (.box (-91) 189 131072) (.box (-91) 191 131072) (.box (-89) 189 131072) (.box (-89) 191 131072)),by decide +kernel⟩

private theorem part2n346 : Verified (leaf row2 307600 500000 907350) (-23) 47 32768 :=
  branch (-23) 47 32768 part2n347 part2n348 part2n349 part2n350

private theorem part2n351 : Verified (leaf row2 307600 500000 907350) (-21) 45 32768 :=
  ⟨(.box (-21) 45 32768),by decide +kernel⟩

private theorem part2n352 : Verified (leaf row2 307600 500000 907350) (-21) 47 32768 :=
  ⟨(.split (.box (-43) 93 65536) (.box (-43) 95 65536) (.box (-41) 93 65536) (.box (-41) 95 65536)),by decide +kernel⟩

private theorem part2n344 : Verified (leaf row2 307600 500000 907350) (-11) 23 16384 :=
  branch (-11) 23 16384 part2n345 part2n346 part2n351 part2n352

private theorem part2n353 : Verified (leaf row2 307600 500000 907350) (-9) 21 16384 :=
  ⟨(.box (-9) 21 16384),by decide +kernel⟩

private theorem part2n354 : Verified (leaf row2 307600 500000 907350) (-9) 23 16384 :=
  ⟨(.split (.box (-19) 45 32768) (.box (-19) 47 32768) (.box (-17) 45 32768) (.box (-17) 47 32768)),by decide +kernel⟩

private theorem part2n342 : Verified (leaf row2 307600 500000 907350) (-5) 11 8192 :=
  branch (-5) 11 8192 part2n343 part2n344 part2n353 part2n354

private theorem part2n314 : Verified (leaf row2 307600 500000 907350) (-3) 5 4096 :=
  branch (-3) 5 4096 part2n315 part2n324 part2n341 part2n342

private theorem part2n357 : Verified (leaf row2 307600 500000 907350) (-15) 25 16384 :=
  ⟨(.box (-15) 25 16384),by decide +kernel⟩

private theorem part2n358 : Verified (leaf row2 307600 500000 907350) (-15) 27 16384 :=
  ⟨(.box (-15) 27 16384),by decide +kernel⟩

private theorem part2n359 : Verified (leaf row2 307600 500000 907350) (-13) 25 16384 :=
  ⟨(.split (.box (-27) 49 32768) (.box (-27) 51 32768) (.split (.box (-51) 97 65536) (.box (-51) 99 65536) (.split (.box (-99) 193 131072) (.box (-99) 195 131072) (.box (-97) 193 131072) (.box (-97) 195 131072)) (.box (-49) 99 65536)) (.split (.box (-51) 101 65536) (.box (-51) 103 65536) (.box (-49) 101 65536) (.box (-49) 103 65536))),by decide +kernel⟩

private theorem part2n360 : Verified (leaf row2 307600 500000 907350) (-13) 27 16384 :=
  ⟨(.split (.box (-27) 53 32768) (.box (-27) 55 32768) (.box (-25) 53 32768) (.box (-25) 55 32768)),by decide +kernel⟩

private theorem part2n356 : Verified (leaf row2 307600 500000 907350) (-7) 13 8192 :=
  branch (-7) 13 8192 part2n357 part2n358 part2n359 part2n360

private theorem part2n361 : Verified (leaf row2 307600 500000 907350) (-7) 15 8192 :=
  ⟨(.split (.box (-15) 29 16384) (.box (-15) 31 16384) (.box (-13) 29 16384) (.box (-13) 31 16384)),by decide +kernel⟩

private theorem part2n365 : Verified (leaf row2 307600 500000 907350) (-47) 97 65536 :=
  ⟨(.split (.box (-95) 193 131072) (.box (-95) 195 131072) (.box (-93) 193 131072) (.box (-93) 195 131072)),by decide +kernel⟩

private theorem part2n366 : Verified (leaf row2 307600 500000 907350) (-47) 99 65536 :=
  ⟨(.split (.box (-95) 197 131072) (.box (-95) 199 131072) (.box (-93) 197 131072) (.box (-93) 199 131072)),by decide +kernel⟩

private theorem part2n367 : Verified (leaf row2 307600 500000 907350) (-45) 97 65536 :=
  ⟨(.split (.box (-91) 193 131072) (.box (-91) 195 131072) (.box (-89) 193 131072) (.box (-89) 195 131072)),by decide +kernel⟩

private theorem part2n368 : Verified (leaf row2 307600 500000 907350) (-45) 99 65536 :=
  ⟨(.split (.box (-91) 197 131072) (.box (-91) 199 131072) (.box (-89) 197 131072) (.box (-89) 199 131072)),by decide +kernel⟩

private theorem part2n364 : Verified (leaf row2 307600 500000 907350) (-23) 49 32768 :=
  branch (-23) 49 32768 part2n365 part2n366 part2n367 part2n368

private theorem part2n369 : Verified (leaf row2 307600 500000 907350) (-23) 51 32768 :=
  ⟨(.split (.split (.box (-95) 201 131072) (.box (-95) 203 131072) (.box (-93) 201 131072) (.box (-93) 203 131072)) (.box (-47) 103 65536) (.split (.box (-91) 201 131072) (.box (-91) 203 131072) (.box (-89) 201 131072) (.box (-89) 203 131072)) (.split (.box (-91) 205 131072) (.box (-91) 207 131072) (.box (-89) 205 131072) (.box (-89) 207 131072))),by decide +kernel⟩

private theorem part2n370 : Verified (leaf row2 307600 500000 907350) (-21) 49 32768 :=
  ⟨(.split (.box (-43) 97 65536) (.split (.box (-87) 197 131072) (.box (-87) 199 131072) (.box (-85) 197 131072) (.box (-85) 199 131072)) (.box (-41) 97 65536) (.box (-41) 99 65536)),by decide +kernel⟩

private theorem part2n371 : Verified (leaf row2 307600 500000 907350) (-21) 51 32768 :=
  ⟨(.split (.split (.box (-87) 201 131072) (.box (-87) 203 131072) (.box (-85) 201 131072) (.box (-85) 203 131072)) (.split (.box (-87) 205 131072) (.box (-87) 207 131072) (.box (-85) 205 131072) (.box (-85) 207 131072)) (.box (-41) 101 65536) (.box (-41) 103 65536)),by decide +kernel⟩

private theorem part2n363 : Verified (leaf row2 307600 500000 907350) (-11) 25 16384 :=
  branch (-11) 25 16384 part2n364 part2n369 part2n370 part2n371

private theorem part2n373 : Verified (leaf row2 307600 500000 907350) (-23) 53 32768 :=
  ⟨(.split (.box (-47) 105 65536) (.box (-47) 107 65536) (.split (.box (-91) 209 131072) (.box (-91) 211 131072) (.box (-89) 209 131072) (.box (-89) 211 131072)) (.box (-45) 107 65536)),by decide +kernel⟩

private theorem part2n374 : Verified (leaf row2 307600 500000 907350) (-23) 55 32768 :=
  ⟨(.split (.box (-47) 109 65536) (.box (-47) 111 65536) (.box (-45) 109 65536) (.box (-45) 111 65536)),by decide +kernel⟩

private theorem part2n375 : Verified (leaf row2 307600 500000 907350) (-21) 53 32768 :=
  ⟨(.split (.box (-43) 105 65536) (.box (-43) 107 65536) (.box (-41) 105 65536) (.box (-41) 107 65536)),by decide +kernel⟩

private theorem part2n376 : Verified (leaf row2 307600 500000 907350) (-21) 55 32768 :=
  ⟨(.split (.box (-43) 109 65536) (.box (-43) 111 65536) (.box (-41) 109 65536) (.box (-41) 111 65536)),by decide +kernel⟩

private theorem part2n372 : Verified (leaf row2 307600 500000 907350) (-11) 27 16384 :=
  branch (-11) 27 16384 part2n373 part2n374 part2n375 part2n376

private theorem part2n377 : Verified (leaf row2 307600 500000 907350) (-9) 25 16384 :=
  ⟨(.split (.box (-19) 49 32768) (.box (-19) 51 32768) (.box (-17) 49 32768) (.box (-17) 51 32768)),by decide +kernel⟩

private theorem part2n378 : Verified (leaf row2 307600 500000 907350) (-9) 27 16384 :=
  ⟨(.split (.split (.box (-39) 105 65536) (.box (-39) 107 65536) (.box (-37) 105 65536) (.box (-37) 107 65536)) (.split (.box (-39) 109 65536) (.box (-39) 111 65536) (.box (-37) 109 65536) (.box (-37) 111 65536)) (.box (-17) 53 32768) (.box (-17) 55 32768)),by decide +kernel⟩

private theorem part2n362 : Verified (leaf row2 307600 500000 907350) (-5) 13 8192 :=
  branch (-5) 13 8192 part2n363 part2n372 part2n377 part2n378

private theorem part2n380 : Verified (leaf row2 307600 500000 907350) (-11) 29 16384 :=
  ⟨(.split (.box (-23) 57 32768) (.box (-23) 59 32768) (.split (.box (-43) 113 65536) (.box (-43) 115 65536) (.box (-41) 113 65536) (.box (-41) 115 65536)) (.split (.box (-43) 117 65536) (.box (-43) 119 65536) (.box (-41) 117 65536) (.box (-41) 119 65536))),by decide +kernel⟩

private theorem part2n381 : Verified (leaf row2 307600 500000 907350) (-11) 31 16384 :=
  ⟨(.split (.box (-23) 61 32768) (.box (-23) 63 32768) (.box (-21) 61 32768) (.box (-21) 63 32768)),by decide +kernel⟩

private theorem part2n382 : Verified (leaf row2 307600 500000 907350) (-9) 29 16384 :=
  ⟨(.split (.split (.box (-39) 113 65536) (.box (-39) 115 65536) (.box (-37) 113 65536) (.box (-37) 115 65536)) (.box (-19) 59 32768) (.box (-17) 57 32768) (.box (-17) 59 32768)),by decide +kernel⟩

private theorem part2n383 : Verified (leaf row2 307600 500000 907350) (-9) 31 16384 :=
  ⟨(.split (.box (-19) 61 32768) (.box (-19) 63 32768) (.box (-17) 61 32768) (.box (-17) 63 32768)),by decide +kernel⟩

private theorem part2n379 : Verified (leaf row2 307600 500000 907350) (-5) 15 8192 :=
  branch (-5) 15 8192 part2n380 part2n381 part2n382 part2n383

private theorem part2n355 : Verified (leaf row2 307600 500000 907350) (-3) 7 4096 :=
  branch (-3) 7 4096 part2n356 part2n361 part2n362 part2n379

private theorem part2n384 : Verified (leaf row2 307600 500000 907350) (-1) 5 4096 :=
  ⟨(.split (.box (-3) 9 8192) (.split (.box (-7) 21 16384) (.box (-7) 23 16384) (.box (-5) 21 16384) (.box (-5) 23 16384)) (.box (-1) 9 8192) (.box (-1) 11 8192)),by decide +kernel⟩

private theorem part2n386 : Verified (leaf row2 307600 500000 907350) (-3) 13 8192 :=
  ⟨(.split (.box (-7) 25 16384) (.box (-7) 27 16384) (.box (-5) 25 16384) (.box (-5) 27 16384)),by decide +kernel⟩

private theorem part2n387 : Verified (leaf row2 307600 500000 907350) (-3) 15 8192 :=
  ⟨(.split (.split (.box (-15) 57 32768) (.box (-15) 59 32768) (.box (-13) 57 32768) (.box (-13) 59 32768)) (.split (.box (-15) 61 32768) (.box (-15) 63 32768) (.box (-13) 61 32768) (.box (-13) 63 32768)) (.box (-5) 29 16384) (.box (-5) 31 16384)),by decide +kernel⟩

private theorem part2n388 : Verified (leaf row2 307600 500000 907350) (-1) 13 8192 :=
  ⟨(.box (-1) 13 8192),by decide +kernel⟩

private theorem part2n389 : Verified (leaf row2 307600 500000 907350) (-1) 15 8192 :=
  ⟨(.box (-1) 15 8192),by decide +kernel⟩

private theorem part2n385 : Verified (leaf row2 307600 500000 907350) (-1) 7 4096 :=
  branch (-1) 7 4096 part2n386 part2n387 part2n388 part2n389

private theorem part2n313 : Verified (leaf row2 307600 500000 907350) (-1) 3 2048 :=
  branch (-1) 3 2048 part2n314 part2n355 part2n384 part2n385

private theorem part2n273 : Verified (leaf row2 307600 500000 907350) (-1) 1 1024 :=
  branch (-1) 1 1024 part2n274 part2n295 part2n300 part2n313

private theorem part2n391 : Verified (leaf row2 307600 500000 907350) (-3) 5 2048 :=
  ⟨(.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.split (.box (-11) 17 8192) (.box (-11) 19 8192) (.box (-9) 17 8192) (.box (-9) 19 8192)) (.box (-5) 11 4096)),by decide +kernel⟩

private theorem part2n392 : Verified (leaf row2 307600 500000 907350) (-3) 7 2048 :=
  ⟨(.split (.box (-7) 13 4096) (.box (-7) 15 4096) (.box (-5) 13 4096) (.box (-5) 15 4096)),by decide +kernel⟩

private theorem part2n395 : Verified (leaf row2 307600 500000 907350) (-7) 17 8192 :=
  ⟨(.split (.box (-15) 33 16384) (.box (-15) 35 16384) (.box (-13) 33 16384) (.box (-13) 35 16384)),by decide +kernel⟩

private theorem part2n396 : Verified (leaf row2 307600 500000 907350) (-7) 19 8192 :=
  ⟨(.box (-7) 19 8192),by decide +kernel⟩

private theorem part2n397 : Verified (leaf row2 307600 500000 907350) (-5) 17 8192 :=
  ⟨(.split (.split (.box (-23) 65 32768) (.box (-23) 67 32768) (.box (-21) 65 32768) (.box (-21) 67 32768)) (.box (-11) 35 16384) (.split (.box (-19) 65 32768) (.box (-19) 67 32768) (.box (-17) 65 32768) (.box (-17) 67 32768)) (.split (.box (-19) 69 32768) (.box (-19) 71 32768) (.box (-17) 69 32768) (.box (-17) 71 32768))),by decide +kernel⟩

private theorem part2n398 : Verified (leaf row2 307600 500000 907350) (-5) 19 8192 :=
  ⟨(.split (.box (-11) 37 16384) (.box (-11) 39 16384) (.box (-9) 37 16384) (.box (-9) 39 16384)),by decide +kernel⟩

private theorem part2n394 : Verified (leaf row2 307600 500000 907350) (-3) 9 4096 :=
  branch (-3) 9 4096 part2n395 part2n396 part2n397 part2n398

private theorem part2n399 : Verified (leaf row2 307600 500000 907350) (-3) 11 4096 :=
  ⟨(.split (.box (-7) 21 8192) (.box (-7) 23 8192) (.split (.box (-11) 41 16384) (.box (-11) 43 16384) (.box (-9) 41 16384) (.box (-9) 43 16384)) (.box (-5) 23 8192)),by decide +kernel⟩

private theorem part2n401 : Verified (leaf row2 307600 500000 907350) (-3) 17 8192 :=
  ⟨(.split (.split (.box (-15) 65 32768) (.box (-15) 67 32768) (.box (-13) 65 32768) (.box (-13) 67 32768)) (.box (-7) 35 16384) (.box (-5) 33 16384) (.box (-5) 35 16384)),by decide +kernel⟩

private theorem part2n402 : Verified (leaf row2 307600 500000 907350) (-3) 19 8192 :=
  ⟨(.split (.box (-7) 37 16384) (.box (-7) 39 16384) (.box (-5) 37 16384) (.box (-5) 39 16384)),by decide +kernel⟩

private theorem part2n403 : Verified (leaf row2 307600 500000 907350) (-1) 17 8192 :=
  ⟨(.box (-1) 17 8192),by decide +kernel⟩

private theorem part2n404 : Verified (leaf row2 307600 500000 907350) (-1) 19 8192 :=
  ⟨(.split (.box (-3) 37 16384) (.box (-3) 39 16384) (.box (-1) 37 16384) (.box (-1) 39 16384)),by decide +kernel⟩

private theorem part2n400 : Verified (leaf row2 307600 500000 907350) (-1) 9 4096 :=
  branch (-1) 9 4096 part2n401 part2n402 part2n403 part2n404

private theorem part2n405 : Verified (leaf row2 307600 500000 907350) (-1) 11 4096 :=
  ⟨(.split (.split (.box (-7) 41 16384) (.box (-7) 43 16384) (.box (-5) 41 16384) (.box (-5) 43 16384)) (.box (-3) 23 8192) (.box (-1) 21 8192) (.box (-1) 23 8192)),by decide +kernel⟩

private theorem part2n393 : Verified (leaf row2 307600 500000 907350) (-1) 5 2048 :=
  branch (-1) 5 2048 part2n394 part2n399 part2n400 part2n405

private theorem part2n406 : Verified (leaf row2 307600 500000 907350) (-1) 7 2048 :=
  ⟨(.split (.split (.box (-7) 25 8192) (.box (-7) 27 8192) (.box (-5) 25 8192) (.box (-5) 27 8192)) (.box (-3) 15 4096) (.split (.box (-3) 25 8192) (.box (-3) 27 8192) (.box (-1) 25 8192) (.box (-1) 27 8192)) (.split (.box (-3) 29 8192) (.box (-3) 31 8192) (.box (-1) 29 8192) (.box (-1) 31 8192))),by decide +kernel⟩

private theorem part2n390 : Verified (leaf row2 307600 500000 907350) (-1) 3 1024 :=
  branch (-1) 3 1024 part2n391 part2n392 part2n393 part2n406

private theorem part2n270 : Verified (leaf row2 307600 500000 907350) (-1) 1 512 :=
  branch (-1) 1 512 part2n271 part2n272 part2n273 part2n390

private theorem part2n408 : Verified (leaf row2 307600 500000 907350) (-3) 5 1024 :=
  ⟨(.box (-3) 5 1024),by decide +kernel⟩

private theorem part2n409 : Verified (leaf row2 307600 500000 907350) (-3) 7 1024 :=
  ⟨(.box (-3) 7 1024),by decide +kernel⟩

private theorem part2n410 : Verified (leaf row2 307600 500000 907350) (-1) 5 1024 :=
  ⟨(.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.split (.box (-3) 21 4096) (.box (-3) 23 4096) (.box (-1) 21 4096) (.box (-1) 23 4096))),by decide +kernel⟩

private theorem part2n411 : Verified (leaf row2 307600 500000 907350) (-1) 7 1024 :=
  ⟨(.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048)),by decide +kernel⟩

private theorem part2n407 : Verified (leaf row2 307600 500000 907350) (-1) 3 512 :=
  branch (-1) 3 512 part2n408 part2n409 part2n410 part2n411

private theorem part2n267 : Verified (leaf row2 307600 500000 907350) (-1) 1 256 :=
  branch (-1) 1 256 part2n268 part2n269 part2n270 part2n407

private theorem part2n412 : Verified (leaf row2 307600 500000 907350) (-1) 3 256 :=
  ⟨(.split (.box (-3) 5 512) (.box (-3) 7 512) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem part2n264 : Verified (leaf row2 307600 500000 907350) (-1) 1 128 :=
  branch (-1) 1 128 part2n265 part2n266 part2n267 part2n412

private theorem part2n414 : Verified (leaf row2 307600 500000 907350) (-3) 5 256 :=
  ⟨(.box (-3) 5 256),by decide +kernel⟩

private theorem part2n415 : Verified (leaf row2 307600 500000 907350) (-3) 7 256 :=
  ⟨(.box (-3) 7 256),by decide +kernel⟩

private theorem part2n416 : Verified (leaf row2 307600 500000 907350) (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.box (-1) 21 1024) (.box (-1) 23 1024))),by decide +kernel⟩

private theorem part2n417 : Verified (leaf row2 307600 500000 907350) (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem part2n413 : Verified (leaf row2 307600 500000 907350) (-1) 3 128 :=
  branch (-1) 3 128 part2n414 part2n415 part2n416 part2n417

private theorem part2n193 : Verified (leaf row2 307600 500000 907350) (-1) 1 64 :=
  branch (-1) 1 64 part2n194 part2n263 part2n264 part2n413

private theorem part2n419 : Verified (leaf row2 307600 500000 907350) (-3) 5 128 :=
  ⟨(.split (.box (-7) 9 256) (.box (-7) 11 256) (.box (-5) 9 256) (.box (-5) 11 256)),by decide +kernel⟩

private theorem part2n420 : Verified (leaf row2 307600 500000 907350) (-3) 7 128 :=
  ⟨(.split (.box (-7) 13 256) (.box (-7) 15 256) (.box (-5) 13 256) (.box (-5) 15 256)),by decide +kernel⟩

private theorem part2n422 : Verified (leaf row2 307600 500000 907350) (-3) 9 256 :=
  ⟨(.box (-3) 9 256),by decide +kernel⟩

private theorem part2n423 : Verified (leaf row2 307600 500000 907350) (-3) 11 256 :=
  ⟨(.box (-3) 11 256),by decide +kernel⟩

private theorem part2n424 : Verified (leaf row2 307600 500000 907350) (-1) 9 256 :=
  ⟨(.split (.box (-3) 17 512) (.box (-3) 19 512) (.split (.box (-3) 33 1024) (.box (-3) 35 1024) (.box (-1) 33 1024) (.box (-1) 35 1024)) (.split (.box (-3) 37 1024) (.box (-3) 39 1024) (.box (-1) 37 1024) (.box (-1) 39 1024))),by decide +kernel⟩

private theorem part2n425 : Verified (leaf row2 307600 500000 907350) (-1) 11 256 :=
  ⟨(.split (.box (-3) 21 512) (.box (-3) 23 512) (.box (-1) 21 512) (.box (-1) 23 512)),by decide +kernel⟩

private theorem part2n421 : Verified (leaf row2 307600 500000 907350) (-1) 5 128 :=
  branch (-1) 5 128 part2n422 part2n423 part2n424 part2n425

private theorem part2n426 : Verified (leaf row2 307600 500000 907350) (-1) 7 128 :=
  ⟨(.split (.box (-3) 13 256) (.box (-3) 15 256) (.split (.box (-3) 25 512) (.box (-3) 27 512) (.box (-1) 25 512) (.box (-1) 27 512)) (.split (.box (-3) 29 512) (.box (-3) 31 512) (.box (-1) 29 512) (.split (.box (-3) 61 1024) (.box (-3) 63 1024) (.box (-1) 61 1024) (.box (-1) 63 1024)))),by decide +kernel⟩

private theorem part2n418 : Verified (leaf row2 307600 500000 907350) (-1) 3 64 :=
  branch (-1) 3 64 part2n419 part2n420 part2n421 part2n426

private theorem part2n170 : Verified (leaf row2 307600 500000 907350) (-1) 1 32 :=
  branch (-1) 1 32 part2n171 part2n188 part2n193 part2n418

private theorem part2n428 : Verified (leaf row2 307600 500000 907350) (-3) 5 64 :=
  ⟨(.split (.box (-7) 9 128) (.box (-7) 11 128) (.split (.box (-11) 17 256) (.box (-11) 19 256) (.box (-9) 17 256) (.box (-9) 19 256)) (.box (-5) 11 128)),by decide +kernel⟩

private theorem part2n429 : Verified (leaf row2 307600 500000 907350) (-3) 7 64 :=
  ⟨(.split (.box (-7) 13 128) (.box (-7) 15 128) (.box (-5) 13 128) (.box (-5) 15 128)),by decide +kernel⟩

private theorem part2n431 : Verified (leaf row2 307600 500000 907350) (-3) 9 128 :=
  ⟨(.split (.box (-7) 17 256) (.box (-7) 19 256) (.box (-5) 17 256) (.box (-5) 19 256)),by decide +kernel⟩

private theorem part2n432 : Verified (leaf row2 307600 500000 907350) (-3) 11 128 :=
  ⟨(.split (.box (-7) 21 256) (.box (-7) 23 256) (.box (-5) 21 256) (.box (-5) 23 256)),by decide +kernel⟩

private theorem part2n434 : Verified (leaf row2 307600 500000 907350) (-3) 17 256 :=
  ⟨(.split (.box (-7) 33 512) (.box (-7) 35 512) (.box (-5) 33 512) (.box (-5) 35 512)),by decide +kernel⟩

private theorem part2n435 : Verified (leaf row2 307600 500000 907350) (-3) 19 256 :=
  ⟨(.split (.box (-7) 37 512) (.box (-7) 39 512) (.box (-5) 37 512) (.split (.box (-11) 77 1024) (.box (-11) 79 1024) (.box (-9) 77 1024) (.box (-9) 79 1024))),by decide +kernel⟩

private theorem part2n437 : Verified (leaf row2 307600 500000 907350) (-3) 33 512 :=
  ⟨(.split (.box (-7) 65 1024) (.box (-7) 67 1024) (.box (-5) 65 1024) (.box (-5) 67 1024)),by decide +kernel⟩

private theorem part2n438 : Verified (leaf row2 307600 500000 907350) (-3) 35 512 :=
  ⟨(.split (.box (-7) 69 1024) (.box (-7) 71 1024) (.box (-5) 69 1024) (.box (-5) 71 1024)),by decide +kernel⟩

private theorem part2n439 : Verified (leaf row2 307600 500000 907350) (-1) 33 512 :=
  ⟨(.split (.box (-3) 65 1024) (.box (-3) 67 1024) (.box (-1) 65 1024) (.box (-1) 67 1024)),by decide +kernel⟩

private theorem part2n440 : Verified (leaf row2 307600 500000 907350) (-1) 35 512 :=
  ⟨(.split (.box (-3) 69 1024) (.box (-3) 71 1024) (.box (-1) 69 1024) (.box (-1) 71 1024)),by decide +kernel⟩

private theorem part2n436 : Verified (leaf row2 307600 500000 907350) (-1) 17 256 :=
  branch (-1) 17 256 part2n437 part2n438 part2n439 part2n440

private theorem part2n442 : Verified (leaf row2 307600 500000 907350) (-3) 37 512 :=
  ⟨(.split (.box (-7) 73 1024) (.box (-7) 75 1024) (.box (-5) 73 1024) (.box (-5) 75 1024)),by decide +kernel⟩

private theorem part2n443 : Verified (leaf row2 307600 500000 907350) (-3) 39 512 :=
  ⟨(.split (.box (-7) 77 1024) (.box (-7) 79 1024) (.box (-5) 77 1024) (.box (-5) 79 1024)),by decide +kernel⟩

private theorem part2n444 : Verified (leaf row2 307600 500000 907350) (-1) 37 512 :=
  ⟨(.split (.box (-3) 73 1024) (.box (-3) 75 1024) (.box (-1) 73 1024) (.box (-1) 75 1024)),by decide +kernel⟩

private theorem part2n445 : Verified (leaf row2 307600 500000 907350) (-1) 39 512 :=
  ⟨(.split (.box (-3) 77 1024) (.box (-3) 79 1024) (.box (-1) 77 1024) (.box (-1) 79 1024)),by decide +kernel⟩

private theorem part2n441 : Verified (leaf row2 307600 500000 907350) (-1) 19 256 :=
  branch (-1) 19 256 part2n442 part2n443 part2n444 part2n445

private theorem part2n433 : Verified (leaf row2 307600 500000 907350) (-1) 9 128 :=
  branch (-1) 9 128 part2n434 part2n435 part2n436 part2n441

private theorem part2n447 : Verified (leaf row2 307600 500000 907350) (-3) 21 256 :=
  ⟨(.split (.box (-7) 41 512) (.box (-7) 43 512) (.split (.box (-11) 81 1024) (.box (-11) 83 1024) (.box (-9) 81 1024) (.box (-9) 83 1024)) (.split (.box (-11) 85 1024) (.box (-11) 87 1024) (.box (-9) 85 1024) (.box (-9) 87 1024))),by decide +kernel⟩

private theorem part2n448 : Verified (leaf row2 307600 500000 907350) (-3) 23 256 :=
  ⟨(.split (.box (-7) 45 512) (.split (.box (-15) 93 1024) (.box (-15) 95 1024) (.box (-13) 93 1024) (.box (-13) 95 1024)) (.split (.box (-11) 89 1024) (.box (-11) 91 1024) (.box (-9) 89 1024) (.box (-9) 91 1024)) (.split (.box (-11) 93 1024) (.box (-11) 95 1024) (.box (-9) 93 1024) (.box (-9) 95 1024))),by decide +kernel⟩

private theorem part2n450 : Verified (leaf row2 307600 500000 907350) (-3) 41 512 :=
  ⟨(.split (.box (-7) 81 1024) (.box (-7) 83 1024) (.box (-5) 81 1024) (.box (-5) 83 1024)),by decide +kernel⟩

private theorem part2n451 : Verified (leaf row2 307600 500000 907350) (-3) 43 512 :=
  ⟨(.split (.box (-7) 85 1024) (.box (-7) 87 1024) (.box (-5) 85 1024) (.box (-5) 87 1024)),by decide +kernel⟩

private theorem part2n452 : Verified (leaf row2 307600 500000 907350) (-1) 41 512 :=
  ⟨(.split (.box (-3) 81 1024) (.box (-3) 83 1024) (.box (-1) 81 1024) (.box (-1) 83 1024)),by decide +kernel⟩

private theorem part2n453 : Verified (leaf row2 307600 500000 907350) (-1) 43 512 :=
  ⟨(.split (.box (-3) 85 1024) (.box (-3) 87 1024) (.box (-1) 85 1024) (.box (-1) 87 1024)),by decide +kernel⟩

private theorem part2n449 : Verified (leaf row2 307600 500000 907350) (-1) 21 256 :=
  branch (-1) 21 256 part2n450 part2n451 part2n452 part2n453

private theorem part2n454 : Verified (leaf row2 307600 500000 907350) (-1) 23 256 :=
  ⟨(.box (-1) 23 256),by decide +kernel⟩

private theorem part2n446 : Verified (leaf row2 307600 500000 907350) (-1) 11 128 :=
  branch (-1) 11 128 part2n447 part2n448 part2n449 part2n454

private theorem part2n430 : Verified (leaf row2 307600 500000 907350) (-1) 5 64 :=
  branch (-1) 5 64 part2n431 part2n432 part2n433 part2n446

private theorem part2n456 : Verified (leaf row2 307600 500000 907350) (-3) 13 128 :=
  ⟨(.split (.box (-7) 25 256) (.box (-7) 27 256) (.box (-5) 25 256) (.split (.box (-11) 53 512) (.box (-11) 55 512) (.box (-9) 53 512) (.split (.box (-19) 109 1024) (.box (-19) 111 1024) (.box (-17) 109 1024) (.box (-17) 111 1024)))),by decide +kernel⟩

private theorem part2n458 : Verified (leaf row2 307600 500000 907350) (-7) 29 256 :=
  ⟨(.box (-7) 29 256),by decide +kernel⟩

private theorem part2n459 : Verified (leaf row2 307600 500000 907350) (-7) 31 256 :=
  ⟨(.box (-7) 31 256),by decide +kernel⟩

private theorem part2n460 : Verified (leaf row2 307600 500000 907350) (-5) 29 256 :=
  ⟨(.split (.box (-11) 57 512) (.box (-11) 59 512) (.split (.box (-19) 113 1024) (.box (-19) 115 1024) (.box (-17) 113 1024) (.box (-17) 115 1024)) (.split (.box (-19) 117 1024) (.box (-19) 119 1024) (.box (-17) 117 1024) (.box (-17) 119 1024))),by decide +kernel⟩

private theorem part2n461 : Verified (leaf row2 307600 500000 907350) (-5) 31 256 :=
  ⟨(.split (.box (-11) 61 512) (.split (.box (-23) 125 1024) (.box (-23) 127 1024) (.box (-21) 125 1024) (.box (-21) 127 1024)) (.split (.box (-19) 121 1024) (.box (-19) 123 1024) (.box (-17) 121 1024) (.box (-17) 123 1024)) (.split (.box (-19) 125 1024) (.box (-19) 127 1024) (.box (-17) 125 1024) (.box (-17) 127 1024))),by decide +kernel⟩

private theorem part2n457 : Verified (leaf row2 307600 500000 907350) (-3) 15 128 :=
  branch (-3) 15 128 part2n458 part2n459 part2n460 part2n461

private theorem part2n464 : Verified (leaf row2 307600 500000 907350) (-7) 49 512 :=
  ⟨(.split (.box (-15) 97 1024) (.box (-15) 99 1024) (.box (-13) 97 1024) (.box (-13) 99 1024)),by decide +kernel⟩

private theorem part2n465 : Verified (leaf row2 307600 500000 907350) (-7) 51 512 :=
  ⟨(.split (.box (-15) 101 1024) (.box (-15) 103 1024) (.box (-13) 101 1024) (.box (-13) 103 1024)),by decide +kernel⟩

private theorem part2n466 : Verified (leaf row2 307600 500000 907350) (-5) 49 512 :=
  ⟨(.split (.box (-11) 97 1024) (.box (-11) 99 1024) (.box (-9) 97 1024) (.box (-9) 99 1024)),by decide +kernel⟩

private theorem part2n467 : Verified (leaf row2 307600 500000 907350) (-5) 51 512 :=
  ⟨(.split (.box (-11) 101 1024) (.box (-11) 103 1024) (.box (-9) 101 1024) (.box (-9) 103 1024)),by decide +kernel⟩

private theorem part2n463 : Verified (leaf row2 307600 500000 907350) (-3) 25 256 :=
  branch (-3) 25 256 part2n464 part2n465 part2n466 part2n467

private theorem part2n469 : Verified (leaf row2 307600 500000 907350) (-7) 53 512 :=
  ⟨(.split (.box (-15) 105 1024) (.box (-15) 107 1024) (.box (-13) 105 1024) (.box (-13) 107 1024)),by decide +kernel⟩

private theorem part2n470 : Verified (leaf row2 307600 500000 907350) (-7) 55 512 :=
  ⟨(.split (.box (-15) 109 1024) (.box (-15) 111 1024) (.box (-13) 109 1024) (.box (-13) 111 1024)),by decide +kernel⟩

private theorem part2n471 : Verified (leaf row2 307600 500000 907350) (-5) 53 512 :=
  ⟨(.split (.box (-11) 105 1024) (.box (-11) 107 1024) (.box (-9) 105 1024) (.box (-9) 107 1024)),by decide +kernel⟩

private theorem part2n472 : Verified (leaf row2 307600 500000 907350) (-5) 55 512 :=
  ⟨(.split (.box (-11) 109 1024) (.box (-11) 111 1024) (.box (-9) 109 1024) (.box (-9) 111 1024)),by decide +kernel⟩

private theorem part2n468 : Verified (leaf row2 307600 500000 907350) (-3) 27 256 :=
  branch (-3) 27 256 part2n469 part2n470 part2n471 part2n472

private theorem part2n473 : Verified (leaf row2 307600 500000 907350) (-1) 25 256 :=
  ⟨(.box (-1) 25 256),by decide +kernel⟩

private theorem part2n474 : Verified (leaf row2 307600 500000 907350) (-1) 27 256 :=
  ⟨(.box (-1) 27 256),by decide +kernel⟩

private theorem part2n462 : Verified (leaf row2 307600 500000 907350) (-1) 13 128 :=
  branch (-1) 13 128 part2n463 part2n468 part2n473 part2n474

private theorem part2n477 : Verified (leaf row2 307600 500000 907350) (-7) 57 512 :=
  ⟨(.split (.box (-15) 113 1024) (.box (-15) 115 1024) (.box (-13) 113 1024) (.box (-13) 115 1024)),by decide +kernel⟩

private theorem part2n478 : Verified (leaf row2 307600 500000 907350) (-7) 59 512 :=
  ⟨(.split (.box (-15) 117 1024) (.box (-15) 119 1024) (.box (-13) 117 1024) (.box (-13) 119 1024)),by decide +kernel⟩

private theorem part2n479 : Verified (leaf row2 307600 500000 907350) (-5) 57 512 :=
  ⟨(.split (.box (-11) 113 1024) (.box (-11) 115 1024) (.box (-9) 113 1024) (.box (-9) 115 1024)),by decide +kernel⟩

private theorem part2n480 : Verified (leaf row2 307600 500000 907350) (-5) 59 512 :=
  ⟨(.split (.box (-11) 117 1024) (.box (-11) 119 1024) (.box (-9) 117 1024) (.box (-9) 119 1024)),by decide +kernel⟩

private theorem part2n476 : Verified (leaf row2 307600 500000 907350) (-3) 29 256 :=
  branch (-3) 29 256 part2n477 part2n478 part2n479 part2n480

private theorem part2n482 : Verified (leaf row2 307600 500000 907350) (-7) 61 512 :=
  ⟨(.split (.box (-15) 121 1024) (.box (-15) 123 1024) (.box (-13) 121 1024) (.box (-13) 123 1024)),by decide +kernel⟩

private theorem part2n483 : Verified (leaf row2 307600 500000 907350) (-7) 63 512 :=
  ⟨(.split (.box (-15) 125 1024) (.box (-15) 127 1024) (.box (-13) 125 1024) (.box (-13) 127 1024)),by decide +kernel⟩

private theorem part2n484 : Verified (leaf row2 307600 500000 907350) (-5) 61 512 :=
  ⟨(.split (.box (-11) 121 1024) (.box (-11) 123 1024) (.box (-9) 121 1024) (.box (-9) 123 1024)),by decide +kernel⟩

private theorem part2n485 : Verified (leaf row2 307600 500000 907350) (-5) 63 512 :=
  ⟨(.split (.box (-11) 125 1024) (.box (-11) 127 1024) (.box (-9) 125 1024) (.box (-9) 127 1024)),by decide +kernel⟩

private theorem part2n481 : Verified (leaf row2 307600 500000 907350) (-3) 31 256 :=
  branch (-3) 31 256 part2n482 part2n483 part2n484 part2n485

private theorem part2n486 : Verified (leaf row2 307600 500000 907350) (-1) 29 256 :=
  ⟨(.box (-1) 29 256),by decide +kernel⟩

private theorem part2n487 : Verified (leaf row2 307600 500000 907350) (-1) 31 256 :=
  ⟨(.box (-1) 31 256),by decide +kernel⟩

private theorem part2n475 : Verified (leaf row2 307600 500000 907350) (-1) 15 128 :=
  branch (-1) 15 128 part2n476 part2n481 part2n486 part2n487

private theorem part2n455 : Verified (leaf row2 307600 500000 907350) (-1) 7 64 :=
  branch (-1) 7 64 part2n456 part2n457 part2n462 part2n475

private theorem part2n427 : Verified (leaf row2 307600 500000 907350) (-1) 3 32 :=
  branch (-1) 3 32 part2n428 part2n429 part2n430 part2n455

private theorem part2n159 : Verified (leaf row2 307600 500000 907350) (-1) 1 16 :=
  branch (-1) 1 16 part2n160 part2n165 part2n170 part2n427

private theorem part2n489 : Verified (leaf row2 307600 500000 907350) (-3) 5 32 :=
  ⟨(.split (.split (.box (-15) 17 128) (.box (-15) 19 128) (.box (-13) 17 128) (.box (-13) 19 128)) (.box (-7) 11 64) (.split (.box (-11) 17 128) (.box (-11) 19 128) (.box (-9) 17 128) (.box (-9) 19 128)) (.split (.box (-11) 21 128) (.box (-11) 23 128) (.box (-9) 21 128) (.box (-9) 23 128))),by decide +kernel⟩

private theorem part2n490 : Verified (leaf row2 307600 500000 907350) (-3) 7 32 :=
  ⟨(.split (.box (-7) 13 64) (.box (-7) 15 64) (.box (-5) 13 64) (.box (-5) 15 64)),by decide +kernel⟩

private theorem part2n492 : Verified (leaf row2 307600 500000 907350) (-3) 9 64 :=
  ⟨(.split (.box (-7) 17 128) (.box (-7) 19 128) (.box (-5) 17 128) (.box (-5) 19 128)),by decide +kernel⟩

private theorem part2n494 : Verified (leaf row2 307600 500000 907350) (-7) 21 128 :=
  ⟨(.box (-7) 21 128),by decide +kernel⟩

private theorem part2n495 : Verified (leaf row2 307600 500000 907350) (-7) 23 128 :=
  ⟨(.box (-7) 23 128),by decide +kernel⟩

private theorem part2n496 : Verified (leaf row2 307600 500000 907350) (-5) 21 128 :=
  ⟨(.split (.box (-11) 41 256) (.box (-11) 43 256) (.box (-9) 41 256) (.split (.box (-19) 85 512) (.box (-19) 87 512) (.box (-17) 85 512) (.split (.box (-35) 173 1024) (.box (-35) 175 1024) (.box (-33) 173 1024) (.box (-33) 175 1024)))),by decide +kernel⟩

private theorem part2n498 : Verified (leaf row2 307600 500000 907350) (-11) 45 256 :=
  ⟨(.box (-11) 45 256),by decide +kernel⟩

private theorem part2n499 : Verified (leaf row2 307600 500000 907350) (-11) 47 256 :=
  ⟨(.box (-11) 47 256),by decide +kernel⟩

private theorem part2n500 : Verified (leaf row2 307600 500000 907350) (-9) 45 256 :=
  ⟨(.split (.box (-19) 89 512) (.box (-19) 91 512) (.split (.box (-35) 177 1024) (.box (-35) 179 1024) (.box (-33) 177 1024) (.box (-33) 179 1024)) (.split (.box (-35) 181 1024) (.box (-35) 183 1024) (.box (-33) 181 1024) (.box (-33) 183 1024))),by decide +kernel⟩

private theorem part2n502 : Verified (leaf row2 307600 500000 907350) (-19) 93 512 :=
  ⟨(.split (.box (-39) 185 1024) (.box (-39) 187 1024) (.box (-37) 185 1024) (.box (-37) 187 1024)),by decide +kernel⟩

private theorem part2n503 : Verified (leaf row2 307600 500000 907350) (-19) 95 512 :=
  ⟨(.split (.box (-39) 189 1024) (.box (-39) 191 1024) (.box (-37) 189 1024) (.box (-37) 191 1024)),by decide +kernel⟩

private theorem part2n504 : Verified (leaf row2 307600 500000 907350) (-17) 93 512 :=
  ⟨(.split (.box (-35) 185 1024) (.box (-35) 187 1024) (.box (-33) 185 1024) (.box (-33) 187 1024)),by decide +kernel⟩

private theorem part2n505 : Verified (leaf row2 307600 500000 907350) (-17) 95 512 :=
  ⟨(.split (.box (-35) 189 1024) (.box (-35) 191 1024) (.box (-33) 189 1024) (.box (-33) 191 1024)),by decide +kernel⟩

private theorem part2n501 : Verified (leaf row2 307600 500000 907350) (-9) 47 256 :=
  branch (-9) 47 256 part2n502 part2n503 part2n504 part2n505

private theorem part2n497 : Verified (leaf row2 307600 500000 907350) (-5) 23 128 :=
  branch (-5) 23 128 part2n498 part2n499 part2n500 part2n501

private theorem part2n493 : Verified (leaf row2 307600 500000 907350) (-3) 11 64 :=
  branch (-3) 11 64 part2n494 part2n495 part2n496 part2n497

private theorem part2n508 : Verified (leaf row2 307600 500000 907350) (-7) 33 256 :=
  ⟨(.box (-7) 33 256),by decide +kernel⟩

private theorem part2n509 : Verified (leaf row2 307600 500000 907350) (-7) 35 256 :=
  ⟨(.split (.box (-15) 69 512) (.box (-15) 71 512) (.box (-13) 69 512) (.split (.box (-27) 141 1024) (.box (-27) 143 1024) (.box (-25) 141 1024) (.box (-25) 143 1024))),by decide +kernel⟩

private theorem part2n511 : Verified (leaf row2 307600 500000 907350) (-11) 65 512 :=
  ⟨(.split (.box (-23) 129 1024) (.box (-23) 131 1024) (.box (-21) 129 1024) (.box (-21) 131 1024)),by decide +kernel⟩

private theorem part2n512 : Verified (leaf row2 307600 500000 907350) (-11) 67 512 :=
  ⟨(.split (.box (-23) 133 1024) (.box (-23) 135 1024) (.box (-21) 133 1024) (.box (-21) 135 1024)),by decide +kernel⟩

private theorem part2n513 : Verified (leaf row2 307600 500000 907350) (-9) 65 512 :=
  ⟨(.split (.box (-19) 129 1024) (.box (-19) 131 1024) (.box (-17) 129 1024) (.box (-17) 131 1024)),by decide +kernel⟩

private theorem part2n514 : Verified (leaf row2 307600 500000 907350) (-9) 67 512 :=
  ⟨(.split (.box (-19) 133 1024) (.box (-19) 135 1024) (.box (-17) 133 1024) (.box (-17) 135 1024)),by decide +kernel⟩

private theorem part2n510 : Verified (leaf row2 307600 500000 907350) (-5) 33 256 :=
  branch (-5) 33 256 part2n511 part2n512 part2n513 part2n514

private theorem part2n516 : Verified (leaf row2 307600 500000 907350) (-11) 69 512 :=
  ⟨(.split (.box (-23) 137 1024) (.box (-23) 139 1024) (.box (-21) 137 1024) (.box (-21) 139 1024)),by decide +kernel⟩

private theorem part2n517 : Verified (leaf row2 307600 500000 907350) (-11) 71 512 :=
  ⟨(.split (.box (-23) 141 1024) (.box (-23) 143 1024) (.box (-21) 141 1024) (.box (-21) 143 1024)),by decide +kernel⟩

private theorem part2n518 : Verified (leaf row2 307600 500000 907350) (-9) 69 512 :=
  ⟨(.split (.box (-19) 137 1024) (.box (-19) 139 1024) (.box (-17) 137 1024) (.box (-17) 139 1024)),by decide +kernel⟩

private theorem part2n519 : Verified (leaf row2 307600 500000 907350) (-9) 71 512 :=
  ⟨(.split (.box (-19) 141 1024) (.box (-19) 143 1024) (.box (-17) 141 1024) (.box (-17) 143 1024)),by decide +kernel⟩

private theorem part2n515 : Verified (leaf row2 307600 500000 907350) (-5) 35 256 :=
  branch (-5) 35 256 part2n516 part2n517 part2n518 part2n519

private theorem part2n507 : Verified (leaf row2 307600 500000 907350) (-3) 17 128 :=
  branch (-3) 17 128 part2n508 part2n509 part2n510 part2n515

private theorem part2n521 : Verified (leaf row2 307600 500000 907350) (-7) 37 256 :=
  ⟨(.split (.box (-15) 73 512) (.box (-15) 75 512) (.split (.box (-27) 145 1024) (.box (-27) 147 1024) (.box (-25) 145 1024) (.box (-25) 147 1024)) (.split (.box (-27) 149 1024) (.box (-27) 151 1024) (.box (-25) 149 1024) (.box (-25) 151 1024))),by decide +kernel⟩

private theorem part2n522 : Verified (leaf row2 307600 500000 907350) (-7) 39 256 :=
  ⟨(.split (.box (-15) 77 512) (.split (.box (-31) 157 1024) (.box (-31) 159 1024) (.box (-29) 157 1024) (.box (-29) 159 1024)) (.split (.box (-27) 153 1024) (.box (-27) 155 1024) (.box (-25) 153 1024) (.box (-25) 155 1024)) (.split (.box (-27) 157 1024) (.box (-27) 159 1024) (.box (-25) 157 1024) (.box (-25) 159 1024))),by decide +kernel⟩

private theorem part2n524 : Verified (leaf row2 307600 500000 907350) (-11) 73 512 :=
  ⟨(.split (.box (-23) 145 1024) (.box (-23) 147 1024) (.box (-21) 145 1024) (.box (-21) 147 1024)),by decide +kernel⟩

private theorem part2n525 : Verified (leaf row2 307600 500000 907350) (-11) 75 512 :=
  ⟨(.split (.box (-23) 149 1024) (.box (-23) 151 1024) (.box (-21) 149 1024) (.box (-21) 151 1024)),by decide +kernel⟩

private theorem part2n526 : Verified (leaf row2 307600 500000 907350) (-9) 73 512 :=
  ⟨(.split (.box (-19) 145 1024) (.box (-19) 147 1024) (.box (-17) 145 1024) (.box (-17) 147 1024)),by decide +kernel⟩

private theorem part2n527 : Verified (leaf row2 307600 500000 907350) (-9) 75 512 :=
  ⟨(.split (.box (-19) 149 1024) (.box (-19) 151 1024) (.box (-17) 149 1024) (.box (-17) 151 1024)),by decide +kernel⟩

private theorem part2n523 : Verified (leaf row2 307600 500000 907350) (-5) 37 256 :=
  branch (-5) 37 256 part2n524 part2n525 part2n526 part2n527

private theorem part2n529 : Verified (leaf row2 307600 500000 907350) (-11) 77 512 :=
  ⟨(.split (.box (-23) 153 1024) (.box (-23) 155 1024) (.box (-21) 153 1024) (.box (-21) 155 1024)),by decide +kernel⟩

private theorem part2n530 : Verified (leaf row2 307600 500000 907350) (-11) 79 512 :=
  ⟨(.split (.box (-23) 157 1024) (.box (-23) 159 1024) (.box (-21) 157 1024) (.box (-21) 159 1024)),by decide +kernel⟩

private theorem part2n531 : Verified (leaf row2 307600 500000 907350) (-9) 77 512 :=
  ⟨(.split (.box (-19) 153 1024) (.box (-19) 155 1024) (.box (-17) 153 1024) (.box (-17) 155 1024)),by decide +kernel⟩

private theorem part2n532 : Verified (leaf row2 307600 500000 907350) (-9) 79 512 :=
  ⟨(.split (.box (-19) 157 1024) (.box (-19) 159 1024) (.box (-17) 157 1024) (.box (-17) 159 1024)),by decide +kernel⟩

private theorem part2n528 : Verified (leaf row2 307600 500000 907350) (-5) 39 256 :=
  branch (-5) 39 256 part2n529 part2n530 part2n531 part2n532

private theorem part2n520 : Verified (leaf row2 307600 500000 907350) (-3) 19 128 :=
  branch (-3) 19 128 part2n521 part2n522 part2n523 part2n528

private theorem part2n533 : Verified (leaf row2 307600 500000 907350) (-1) 17 128 :=
  ⟨(.split (.box (-3) 33 256) (.box (-3) 35 256) (.box (-1) 33 256) (.box (-1) 35 256)),by decide +kernel⟩

private theorem part2n534 : Verified (leaf row2 307600 500000 907350) (-1) 19 128 :=
  ⟨(.box (-1) 19 128),by decide +kernel⟩

private theorem part2n506 : Verified (leaf row2 307600 500000 907350) (-1) 9 64 :=
  branch (-1) 9 64 part2n507 part2n520 part2n533 part2n534

private theorem part2n538 : Verified (leaf row2 307600 500000 907350) (-15) 81 512 :=
  ⟨(.split (.box (-31) 161 1024) (.box (-31) 163 1024) (.box (-29) 161 1024) (.box (-29) 163 1024)),by decide +kernel⟩

private theorem part2n539 : Verified (leaf row2 307600 500000 907350) (-15) 83 512 :=
  ⟨(.split (.box (-31) 165 1024) (.box (-31) 167 1024) (.box (-29) 165 1024) (.box (-29) 167 1024)),by decide +kernel⟩

private theorem part2n540 : Verified (leaf row2 307600 500000 907350) (-13) 81 512 :=
  ⟨(.split (.box (-27) 161 1024) (.box (-27) 163 1024) (.box (-25) 161 1024) (.box (-25) 163 1024)),by decide +kernel⟩

private theorem part2n541 : Verified (leaf row2 307600 500000 907350) (-13) 83 512 :=
  ⟨(.split (.box (-27) 165 1024) (.box (-27) 167 1024) (.box (-25) 165 1024) (.box (-25) 167 1024)),by decide +kernel⟩

private theorem part2n537 : Verified (leaf row2 307600 500000 907350) (-7) 41 256 :=
  branch (-7) 41 256 part2n538 part2n539 part2n540 part2n541

private theorem part2n543 : Verified (leaf row2 307600 500000 907350) (-15) 85 512 :=
  ⟨(.split (.box (-31) 169 1024) (.box (-31) 171 1024) (.box (-29) 169 1024) (.box (-29) 171 1024)),by decide +kernel⟩

private theorem part2n544 : Verified (leaf row2 307600 500000 907350) (-15) 87 512 :=
  ⟨(.split (.box (-31) 173 1024) (.box (-31) 175 1024) (.box (-29) 173 1024) (.box (-29) 175 1024)),by decide +kernel⟩

private theorem part2n545 : Verified (leaf row2 307600 500000 907350) (-13) 85 512 :=
  ⟨(.split (.box (-27) 169 1024) (.box (-27) 171 1024) (.box (-25) 169 1024) (.box (-25) 171 1024)),by decide +kernel⟩

private theorem part2n546 : Verified (leaf row2 307600 500000 907350) (-13) 87 512 :=
  ⟨(.split (.box (-27) 173 1024) (.box (-27) 175 1024) (.box (-25) 173 1024) (.box (-25) 175 1024)),by decide +kernel⟩

private theorem part2n542 : Verified (leaf row2 307600 500000 907350) (-7) 43 256 :=
  branch (-7) 43 256 part2n543 part2n544 part2n545 part2n546

private theorem part2n547 : Verified (leaf row2 307600 500000 907350) (-5) 41 256 :=
  ⟨(.box (-5) 41 256),by decide +kernel⟩

private theorem part2n548 : Verified (leaf row2 307600 500000 907350) (-5) 43 256 :=
  ⟨(.box (-5) 43 256),by decide +kernel⟩

private theorem part2n536 : Verified (leaf row2 307600 500000 907350) (-3) 21 128 :=
  branch (-3) 21 128 part2n537 part2n542 part2n547 part2n548

private theorem part2n551 : Verified (leaf row2 307600 500000 907350) (-15) 89 512 :=
  ⟨(.split (.box (-31) 177 1024) (.box (-31) 179 1024) (.box (-29) 177 1024) (.box (-29) 179 1024)),by decide +kernel⟩

private theorem part2n552 : Verified (leaf row2 307600 500000 907350) (-15) 91 512 :=
  ⟨(.split (.box (-31) 181 1024) (.box (-31) 183 1024) (.box (-29) 181 1024) (.box (-29) 183 1024)),by decide +kernel⟩

private theorem part2n553 : Verified (leaf row2 307600 500000 907350) (-13) 89 512 :=
  ⟨(.split (.box (-27) 177 1024) (.box (-27) 179 1024) (.box (-25) 177 1024) (.box (-25) 179 1024)),by decide +kernel⟩

private theorem part2n554 : Verified (leaf row2 307600 500000 907350) (-13) 91 512 :=
  ⟨(.split (.box (-27) 181 1024) (.box (-27) 183 1024) (.box (-25) 181 1024) (.box (-25) 183 1024)),by decide +kernel⟩

private theorem part2n550 : Verified (leaf row2 307600 500000 907350) (-7) 45 256 :=
  branch (-7) 45 256 part2n551 part2n552 part2n553 part2n554

private theorem part2n556 : Verified (leaf row2 307600 500000 907350) (-15) 93 512 :=
  ⟨(.split (.box (-31) 185 1024) (.box (-31) 187 1024) (.box (-29) 185 1024) (.box (-29) 187 1024)),by decide +kernel⟩

private theorem part2n557 : Verified (leaf row2 307600 500000 907350) (-15) 95 512 :=
  ⟨(.split (.box (-31) 189 1024) (.box (-31) 191 1024) (.box (-29) 189 1024) (.box (-29) 191 1024)),by decide +kernel⟩

private theorem part2n558 : Verified (leaf row2 307600 500000 907350) (-13) 93 512 :=
  ⟨(.split (.box (-27) 185 1024) (.box (-27) 187 1024) (.box (-25) 185 1024) (.box (-25) 187 1024)),by decide +kernel⟩

private theorem part2n559 : Verified (leaf row2 307600 500000 907350) (-13) 95 512 :=
  ⟨(.split (.box (-27) 189 1024) (.box (-27) 191 1024) (.box (-25) 189 1024) (.box (-25) 191 1024)),by decide +kernel⟩

private theorem part2n555 : Verified (leaf row2 307600 500000 907350) (-7) 47 256 :=
  branch (-7) 47 256 part2n556 part2n557 part2n558 part2n559

private theorem part2n560 : Verified (leaf row2 307600 500000 907350) (-5) 45 256 :=
  ⟨(.box (-5) 45 256),by decide +kernel⟩

private theorem part2n561 : Verified (leaf row2 307600 500000 907350) (-5) 47 256 :=
  ⟨(.box (-5) 47 256),by decide +kernel⟩

private theorem part2n549 : Verified (leaf row2 307600 500000 907350) (-3) 23 128 :=
  branch (-3) 23 128 part2n550 part2n555 part2n560 part2n561

private theorem part2n562 : Verified (leaf row2 307600 500000 907350) (-1) 21 128 :=
  ⟨(.box (-1) 21 128),by decide +kernel⟩

private theorem part2n563 : Verified (leaf row2 307600 500000 907350) (-1) 23 128 :=
  ⟨(.box (-1) 23 128),by decide +kernel⟩

private theorem part2n535 : Verified (leaf row2 307600 500000 907350) (-1) 11 64 :=
  branch (-1) 11 64 part2n536 part2n549 part2n562 part2n563

private theorem part2n491 : Verified (leaf row2 307600 500000 907350) (-1) 5 32 :=
  branch (-1) 5 32 part2n492 part2n493 part2n506 part2n535

private theorem part2n566 : Verified (leaf row2 307600 500000 907350) (-7) 25 128 :=
  ⟨(.box (-7) 25 128),by decide +kernel⟩

private theorem part2n567 : Verified (leaf row2 307600 500000 907350) (-7) 27 128 :=
  ⟨(.box (-7) 27 128),by decide +kernel⟩

private theorem part2n569 : Verified (leaf row2 307600 500000 907350) (-11) 49 256 :=
  ⟨(.box (-11) 49 256),by decide +kernel⟩

private theorem part2n570 : Verified (leaf row2 307600 500000 907350) (-11) 51 256 :=
  ⟨(.split (.box (-23) 101 512) (.box (-23) 103 512) (.split (.box (-43) 201 1024) (.box (-43) 203 1024) (.box (-41) 201 1024) (.box (-41) 203 1024)) (.split (.box (-43) 205 1024) (.box (-43) 207 1024) (.box (-41) 205 1024) (.box (-41) 207 1024))),by decide +kernel⟩

private theorem part2n572 : Verified (leaf row2 307600 500000 907350) (-19) 97 512 :=
  ⟨(.split (.box (-39) 193 1024) (.box (-39) 195 1024) (.box (-37) 193 1024) (.box (-37) 195 1024)),by decide +kernel⟩

private theorem part2n573 : Verified (leaf row2 307600 500000 907350) (-19) 99 512 :=
  ⟨(.split (.box (-39) 197 1024) (.box (-39) 199 1024) (.box (-37) 197 1024) (.box (-37) 199 1024)),by decide +kernel⟩

private theorem part2n574 : Verified (leaf row2 307600 500000 907350) (-17) 97 512 :=
  ⟨(.split (.box (-35) 193 1024) (.box (-35) 195 1024) (.box (-33) 193 1024) (.box (-33) 195 1024)),by decide +kernel⟩

private theorem part2n575 : Verified (leaf row2 307600 500000 907350) (-17) 99 512 :=
  ⟨(.split (.box (-35) 197 1024) (.box (-35) 199 1024) (.box (-33) 197 1024) (.box (-33) 199 1024)),by decide +kernel⟩

private theorem part2n571 : Verified (leaf row2 307600 500000 907350) (-9) 49 256 :=
  branch (-9) 49 256 part2n572 part2n573 part2n574 part2n575

private theorem part2n577 : Verified (leaf row2 307600 500000 907350) (-19) 101 512 :=
  ⟨(.split (.box (-39) 201 1024) (.box (-39) 203 1024) (.box (-37) 201 1024) (.box (-37) 203 1024)),by decide +kernel⟩

private theorem part2n578 : Verified (leaf row2 307600 500000 907350) (-19) 103 512 :=
  ⟨(.split (.box (-39) 205 1024) (.box (-39) 207 1024) (.box (-37) 205 1024) (.box (-37) 207 1024)),by decide +kernel⟩

private theorem part2n579 : Verified (leaf row2 307600 500000 907350) (-17) 101 512 :=
  ⟨(.split (.box (-35) 201 1024) (.box (-35) 203 1024) (.box (-33) 201 1024) (.box (-33) 203 1024)),by decide +kernel⟩

private theorem part2n580 : Verified (leaf row2 307600 500000 907350) (-17) 103 512 :=
  ⟨(.split (.box (-35) 205 1024) (.box (-35) 207 1024) (.box (-33) 205 1024) (.box (-33) 207 1024)),by decide +kernel⟩

private theorem part2n576 : Verified (leaf row2 307600 500000 907350) (-9) 51 256 :=
  branch (-9) 51 256 part2n577 part2n578 part2n579 part2n580

private theorem part2n568 : Verified (leaf row2 307600 500000 907350) (-5) 25 128 :=
  branch (-5) 25 128 part2n569 part2n570 part2n571 part2n576

private theorem part2n582 : Verified (leaf row2 307600 500000 907350) (-11) 53 256 :=
  ⟨(.split (.box (-23) 105 512) (.box (-23) 107 512) (.split (.box (-43) 209 1024) (.box (-43) 211 1024) (.box (-41) 209 1024) (.box (-41) 211 1024)) (.split (.box (-43) 213 1024) (.box (-43) 215 1024) (.box (-41) 213 1024) (.box (-41) 215 1024))),by decide +kernel⟩

private theorem part2n584 : Verified (leaf row2 307600 500000 907350) (-23) 109 512 :=
  ⟨(.split (.box (-47) 217 1024) (.box (-47) 219 1024) (.box (-45) 217 1024) (.box (-45) 219 1024)),by decide +kernel⟩

private theorem part2n585 : Verified (leaf row2 307600 500000 907350) (-23) 111 512 :=
  ⟨(.split (.box (-47) 221 1024) (.box (-47) 223 1024) (.box (-45) 221 1024) (.box (-45) 223 1024)),by decide +kernel⟩

private theorem part2n586 : Verified (leaf row2 307600 500000 907350) (-21) 109 512 :=
  ⟨(.split (.box (-43) 217 1024) (.box (-43) 219 1024) (.box (-41) 217 1024) (.box (-41) 219 1024)),by decide +kernel⟩

private theorem part2n587 : Verified (leaf row2 307600 500000 907350) (-21) 111 512 :=
  ⟨(.split (.box (-43) 221 1024) (.box (-43) 223 1024) (.box (-41) 221 1024) (.box (-41) 223 1024)),by decide +kernel⟩

private theorem part2n583 : Verified (leaf row2 307600 500000 907350) (-11) 55 256 :=
  branch (-11) 55 256 part2n584 part2n585 part2n586 part2n587

private theorem part2n589 : Verified (leaf row2 307600 500000 907350) (-19) 105 512 :=
  ⟨(.split (.box (-39) 209 1024) (.box (-39) 211 1024) (.box (-37) 209 1024) (.box (-37) 211 1024)),by decide +kernel⟩

private theorem part2n590 : Verified (leaf row2 307600 500000 907350) (-19) 107 512 :=
  ⟨(.split (.box (-39) 213 1024) (.box (-39) 215 1024) (.box (-37) 213 1024) (.box (-37) 215 1024)),by decide +kernel⟩

private theorem part2n591 : Verified (leaf row2 307600 500000 907350) (-17) 105 512 :=
  ⟨(.split (.box (-35) 209 1024) (.box (-35) 211 1024) (.box (-33) 209 1024) (.box (-33) 211 1024)),by decide +kernel⟩

private theorem part2n592 : Verified (leaf row2 307600 500000 907350) (-17) 107 512 :=
  ⟨(.split (.box (-35) 213 1024) (.box (-35) 215 1024) (.box (-33) 213 1024) (.box (-33) 215 1024)),by decide +kernel⟩

private theorem part2n588 : Verified (leaf row2 307600 500000 907350) (-9) 53 256 :=
  branch (-9) 53 256 part2n589 part2n590 part2n591 part2n592

private theorem part2n594 : Verified (leaf row2 307600 500000 907350) (-19) 109 512 :=
  ⟨(.split (.box (-39) 217 1024) (.box (-39) 219 1024) (.box (-37) 217 1024) (.box (-37) 219 1024)),by decide +kernel⟩

private theorem part2n595 : Verified (leaf row2 307600 500000 907350) (-19) 111 512 :=
  ⟨(.split (.box (-39) 221 1024) (.box (-39) 223 1024) (.box (-37) 221 1024) (.box (-37) 223 1024)),by decide +kernel⟩

private theorem part2n596 : Verified (leaf row2 307600 500000 907350) (-17) 109 512 :=
  ⟨(.split (.box (-35) 217 1024) (.box (-35) 219 1024) (.box (-33) 217 1024) (.box (-33) 219 1024)),by decide +kernel⟩

private theorem part2n597 : Verified (leaf row2 307600 500000 907350) (-17) 111 512 :=
  ⟨(.split (.box (-35) 221 1024) (.box (-35) 223 1024) (.box (-33) 221 1024) (.box (-33) 223 1024)),by decide +kernel⟩

private theorem part2n593 : Verified (leaf row2 307600 500000 907350) (-9) 55 256 :=
  branch (-9) 55 256 part2n594 part2n595 part2n596 part2n597

private theorem part2n581 : Verified (leaf row2 307600 500000 907350) (-5) 27 128 :=
  branch (-5) 27 128 part2n582 part2n583 part2n588 part2n593

private theorem part2n565 : Verified (leaf row2 307600 500000 907350) (-3) 13 64 :=
  branch (-3) 13 64 part2n566 part2n567 part2n568 part2n581

private theorem part2n599 : Verified (leaf row2 307600 500000 907350) (-7) 29 128 :=
  ⟨(.split (.box (-15) 57 256) (.box (-15) 59 256) (.box (-13) 57 256) (.split (.box (-27) 117 512) (.box (-27) 119 512) (.box (-25) 117 512) (.box (-25) 119 512))),by decide +kernel⟩

private theorem part2n600 : Verified (leaf row2 307600 500000 907350) (-7) 31 128 :=
  ⟨(.split (.box (-15) 61 256) (.box (-15) 63 256) (.split (.box (-27) 121 512) (.box (-27) 123 512) (.box (-25) 121 512) (.box (-25) 123 512)) (.box (-13) 63 256)),by decide +kernel⟩

private theorem part2n603 : Verified (leaf row2 307600 500000 907350) (-23) 113 512 :=
  ⟨(.split (.box (-47) 225 1024) (.box (-47) 227 1024) (.box (-45) 225 1024) (.box (-45) 227 1024)),by decide +kernel⟩

private theorem part2n604 : Verified (leaf row2 307600 500000 907350) (-23) 115 512 :=
  ⟨(.split (.box (-47) 229 1024) (.box (-47) 231 1024) (.box (-45) 229 1024) (.box (-45) 231 1024)),by decide +kernel⟩

private theorem part2n605 : Verified (leaf row2 307600 500000 907350) (-21) 113 512 :=
  ⟨(.split (.box (-43) 225 1024) (.box (-43) 227 1024) (.box (-41) 225 1024) (.box (-41) 227 1024)),by decide +kernel⟩

private theorem part2n606 : Verified (leaf row2 307600 500000 907350) (-21) 115 512 :=
  ⟨(.split (.box (-43) 229 1024) (.box (-43) 231 1024) (.box (-41) 229 1024) (.box (-41) 231 1024)),by decide +kernel⟩

private theorem part2n602 : Verified (leaf row2 307600 500000 907350) (-11) 57 256 :=
  branch (-11) 57 256 part2n603 part2n604 part2n605 part2n606

private theorem part2n608 : Verified (leaf row2 307600 500000 907350) (-23) 117 512 :=
  ⟨(.split (.box (-47) 233 1024) (.box (-47) 235 1024) (.box (-45) 233 1024) (.box (-45) 235 1024)),by decide +kernel⟩

private theorem part2n609 : Verified (leaf row2 307600 500000 907350) (-23) 119 512 :=
  ⟨(.split (.box (-47) 237 1024) (.box (-47) 239 1024) (.box (-45) 237 1024) (.box (-45) 239 1024)),by decide +kernel⟩

private theorem part2n610 : Verified (leaf row2 307600 500000 907350) (-21) 117 512 :=
  ⟨(.split (.box (-43) 233 1024) (.box (-43) 235 1024) (.box (-41) 233 1024) (.box (-41) 235 1024)),by decide +kernel⟩

private theorem part2n611 : Verified (leaf row2 307600 500000 907350) (-21) 119 512 :=
  ⟨(.split (.box (-43) 237 1024) (.box (-43) 239 1024) (.box (-41) 237 1024) (.box (-41) 239 1024)),by decide +kernel⟩

private theorem part2n607 : Verified (leaf row2 307600 500000 907350) (-11) 59 256 :=
  branch (-11) 59 256 part2n608 part2n609 part2n610 part2n611

private theorem part2n613 : Verified (leaf row2 307600 500000 907350) (-19) 113 512 :=
  ⟨(.split (.box (-39) 225 1024) (.box (-39) 227 1024) (.box (-37) 225 1024) (.box (-37) 227 1024)),by decide +kernel⟩

private theorem part2n614 : Verified (leaf row2 307600 500000 907350) (-19) 115 512 :=
  ⟨(.split (.box (-39) 229 1024) (.box (-39) 231 1024) (.box (-37) 229 1024) (.box (-37) 231 1024)),by decide +kernel⟩

private theorem part2n615 : Verified (leaf row2 307600 500000 907350) (-17) 113 512 :=
  ⟨(.split (.box (-35) 225 1024) (.box (-35) 227 1024) (.box (-33) 225 1024) (.box (-33) 227 1024)),by decide +kernel⟩

private theorem part2n616 : Verified (leaf row2 307600 500000 907350) (-17) 115 512 :=
  ⟨(.split (.box (-35) 229 1024) (.box (-35) 231 1024) (.box (-33) 229 1024) (.box (-33) 231 1024)),by decide +kernel⟩

private theorem part2n612 : Verified (leaf row2 307600 500000 907350) (-9) 57 256 :=
  branch (-9) 57 256 part2n613 part2n614 part2n615 part2n616

private theorem part2n617 : Verified (leaf row2 307600 500000 907350) (-9) 59 256 :=
  ⟨(.box (-9) 59 256),by decide +kernel⟩

private theorem part2n601 : Verified (leaf row2 307600 500000 907350) (-5) 29 128 :=
  branch (-5) 29 128 part2n602 part2n607 part2n612 part2n617

private theorem part2n620 : Verified (leaf row2 307600 500000 907350) (-23) 121 512 :=
  ⟨(.split (.box (-47) 241 1024) (.box (-47) 243 1024) (.box (-45) 241 1024) (.box (-45) 243 1024)),by decide +kernel⟩

private theorem part2n621 : Verified (leaf row2 307600 500000 907350) (-23) 123 512 :=
  ⟨(.split (.box (-47) 245 1024) (.box (-47) 247 1024) (.box (-45) 245 1024) (.box (-45) 247 1024)),by decide +kernel⟩

private theorem part2n622 : Verified (leaf row2 307600 500000 907350) (-21) 121 512 :=
  ⟨(.split (.box (-43) 241 1024) (.box (-43) 243 1024) (.box (-41) 241 1024) (.box (-41) 243 1024)),by decide +kernel⟩

private theorem part2n623 : Verified (leaf row2 307600 500000 907350) (-21) 123 512 :=
  ⟨(.split (.box (-43) 245 1024) (.box (-43) 247 1024) (.box (-41) 245 1024) (.box (-41) 247 1024)),by decide +kernel⟩

private theorem part2n619 : Verified (leaf row2 307600 500000 907350) (-11) 61 256 :=
  branch (-11) 61 256 part2n620 part2n621 part2n622 part2n623

private theorem part2n624 : Verified (leaf row2 307600 500000 907350) (-11) 63 256 :=
  ⟨(.split (.box (-23) 125 512) (.box (-23) 127 512) (.split (.box (-43) 249 1024) (.box (-43) 251 1024) (.box (-41) 249 1024) (.box (-41) 251 1024)) (.split (.box (-43) 253 1024) (.box (-43) 255 1024) (.box (-41) 253 1024) (.box (-41) 255 1024))),by decide +kernel⟩

private theorem part2n625 : Verified (leaf row2 307600 500000 907350) (-9) 61 256 :=
  ⟨(.box (-9) 61 256),by decide +kernel⟩

private theorem part2n626 : Verified (leaf row2 307600 500000 907350) (-9) 63 256 :=
  ⟨(.box (-9) 63 256),by decide +kernel⟩

private theorem part2n618 : Verified (leaf row2 307600 500000 907350) (-5) 31 128 :=
  branch (-5) 31 128 part2n619 part2n624 part2n625 part2n626

private theorem part2n598 : Verified (leaf row2 307600 500000 907350) (-3) 15 64 :=
  branch (-3) 15 64 part2n599 part2n600 part2n601 part2n618

private theorem part2n630 : Verified (leaf row2 307600 500000 907350) (-15) 97 512 :=
  ⟨(.split (.box (-31) 193 1024) (.box (-31) 195 1024) (.box (-29) 193 1024) (.box (-29) 195 1024)),by decide +kernel⟩

private theorem part2n631 : Verified (leaf row2 307600 500000 907350) (-15) 99 512 :=
  ⟨(.split (.box (-31) 197 1024) (.box (-31) 199 1024) (.box (-29) 197 1024) (.box (-29) 199 1024)),by decide +kernel⟩

private theorem part2n632 : Verified (leaf row2 307600 500000 907350) (-13) 97 512 :=
  ⟨(.split (.box (-27) 193 1024) (.box (-27) 195 1024) (.box (-25) 193 1024) (.box (-25) 195 1024)),by decide +kernel⟩

private theorem part2n633 : Verified (leaf row2 307600 500000 907350) (-13) 99 512 :=
  ⟨(.split (.box (-27) 197 1024) (.box (-27) 199 1024) (.box (-25) 197 1024) (.box (-25) 199 1024)),by decide +kernel⟩

private theorem part2n629 : Verified (leaf row2 307600 500000 907350) (-7) 49 256 :=
  branch (-7) 49 256 part2n630 part2n631 part2n632 part2n633

private theorem part2n634 : Verified (leaf row2 307600 500000 907350) (-7) 51 256 :=
  ⟨(.box (-7) 51 256),by decide +kernel⟩

private theorem part2n635 : Verified (leaf row2 307600 500000 907350) (-5) 49 256 :=
  ⟨(.box (-5) 49 256),by decide +kernel⟩

private theorem part2n636 : Verified (leaf row2 307600 500000 907350) (-5) 51 256 :=
  ⟨(.box (-5) 51 256),by decide +kernel⟩

private theorem part2n628 : Verified (leaf row2 307600 500000 907350) (-3) 25 128 :=
  branch (-3) 25 128 part2n629 part2n634 part2n635 part2n636

private theorem part2n637 : Verified (leaf row2 307600 500000 907350) (-3) 27 128 :=
  ⟨(.box (-3) 27 128),by decide +kernel⟩

private theorem part2n638 : Verified (leaf row2 307600 500000 907350) (-1) 25 128 :=
  ⟨(.box (-1) 25 128),by decide +kernel⟩

private theorem part2n639 : Verified (leaf row2 307600 500000 907350) (-1) 27 128 :=
  ⟨(.box (-1) 27 128),by decide +kernel⟩

private theorem part2n627 : Verified (leaf row2 307600 500000 907350) (-1) 13 64 :=
  branch (-1) 13 64 part2n628 part2n637 part2n638 part2n639

private theorem part2n640 : Verified (leaf row2 307600 500000 907350) (-1) 15 64 :=
  ⟨(.box (-1) 15 64),by decide +kernel⟩

private theorem part2n564 : Verified (leaf row2 307600 500000 907350) (-1) 7 32 :=
  branch (-1) 7 32 part2n565 part2n598 part2n627 part2n640

private theorem part2n488 : Verified (leaf row2 307600 500000 907350) (-1) 3 16 :=
  branch (-1) 3 16 part2n489 part2n490 part2n491 part2n564

private theorem part2n148 : Verified (leaf row2 307600 500000 907350) (-1) 1 8 :=
  branch (-1) 1 8 part2n149 part2n158 part2n159 part2n488

private theorem part2n642 : Verified (leaf row2 307600 500000 907350) (-3) 5 16 :=
  ⟨(.box (-3) 5 16),by decide +kernel⟩

private theorem part2n643 : Verified (leaf row2 307600 500000 907350) (-3) 7 16 :=
  ⟨(.box (-3) 7 16),by decide +kernel⟩

private theorem part2n645 : Verified (leaf row2 307600 500000 907350) (-3) 9 32 :=
  ⟨(.box (-3) 9 32),by decide +kernel⟩

private theorem part2n646 : Verified (leaf row2 307600 500000 907350) (-3) 11 32 :=
  ⟨(.box (-3) 11 32),by decide +kernel⟩

private theorem part2n647 : Verified (leaf row2 307600 500000 907350) (-1) 9 32 :=
  ⟨(.split (.split (.box (-7) 33 128) (.box (-7) 35 128) (.split (.box (-11) 65 256) (.box (-11) 67 256) (.box (-9) 65 256) (.box (-9) 67 256)) (.box (-5) 35 128)) (.box (-3) 19 64) (.box (-1) 17 64) (.box (-1) 19 64)),by decide +kernel⟩

private theorem part2n648 : Verified (leaf row2 307600 500000 907350) (-1) 11 32 :=
  ⟨(.split (.box (-3) 21 64) (.box (-3) 23 64) (.box (-1) 21 64) (.box (-1) 23 64)),by decide +kernel⟩

private theorem part2n644 : Verified (leaf row2 307600 500000 907350) (-1) 5 16 :=
  branch (-1) 5 16 part2n645 part2n646 part2n647 part2n648

private theorem part2n649 : Verified (leaf row2 307600 500000 907350) (-1) 7 16 :=
  ⟨(.box (-1) 7 16),by decide +kernel⟩

private theorem part2n641 : Verified (leaf row2 307600 500000 907350) (-1) 3 8 :=
  branch (-1) 3 8 part2n642 part2n643 part2n644 part2n649

private theorem part2n145 : Verified (leaf row2 307600 500000 907350) (-1) 1 4 :=
  branch (-1) 1 4 part2n146 part2n147 part2n148 part2n641

private theorem part2n650 : Verified (leaf row2 307600 500000 907350) (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem part2n142 : Verified (leaf row2 307600 500000 907350) (-1) 1 2 :=
  branch (-1) 1 2 part2n143 part2n144 part2n145 part2n650

private theorem part2n652 : Verified (leaf row2 307600 500000 907350) 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem part2n654 : Verified (leaf row2 307600 500000 907350) 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem part2n656 : Verified (leaf row2 307600 500000 907350) 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem part2n658 : Verified (leaf row2 307600 500000 907350) 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem part2n660 : Verified (leaf row2 307600 500000 907350) 1 (-3) 64 :=
  ⟨(.box 1 (-3) 64),by decide +kernel⟩

private theorem part2n661 : Verified (leaf row2 307600 500000 907350) 1 (-1) 64 :=
  ⟨(.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)),by decide +kernel⟩

private theorem part2n662 : Verified (leaf row2 307600 500000 907350) 3 (-3) 64 :=
  ⟨(.box 3 (-3) 64),by decide +kernel⟩

private theorem part2n663 : Verified (leaf row2 307600 500000 907350) 3 (-1) 64 :=
  ⟨(.box 3 (-1) 64),by decide +kernel⟩

private theorem part2n659 : Verified (leaf row2 307600 500000 907350) 1 (-1) 32 :=
  branch 1 (-1) 32 part2n660 part2n661 part2n662 part2n663

private theorem part2n664 : Verified (leaf row2 307600 500000 907350) 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem part2n665 : Verified (leaf row2 307600 500000 907350) 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem part2n657 : Verified (leaf row2 307600 500000 907350) 1 (-1) 16 :=
  branch 1 (-1) 16 part2n658 part2n659 part2n664 part2n665

private theorem part2n666 : Verified (leaf row2 307600 500000 907350) 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem part2n667 : Verified (leaf row2 307600 500000 907350) 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem part2n655 : Verified (leaf row2 307600 500000 907350) 1 (-1) 8 :=
  branch 1 (-1) 8 part2n656 part2n657 part2n666 part2n667

private theorem part2n668 : Verified (leaf row2 307600 500000 907350) 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem part2n669 : Verified (leaf row2 307600 500000 907350) 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem part2n653 : Verified (leaf row2 307600 500000 907350) 1 (-1) 4 :=
  branch 1 (-1) 4 part2n654 part2n655 part2n668 part2n669

private theorem part2n670 : Verified (leaf row2 307600 500000 907350) 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem part2n671 : Verified (leaf row2 307600 500000 907350) 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem part2n651 : Verified (leaf row2 307600 500000 907350) 1 (-1) 2 :=
  branch 1 (-1) 2 part2n652 part2n653 part2n670 part2n671

private theorem part2n682 : Verified (leaf row2 307600 500000 907350) 1 1 2048 :=
  ⟨(.split (.box 1 1 4096) (.box 1 3 4096) (.box 3 1 4096) (.box 3 3 4096)),by decide +kernel⟩

private theorem part2n683 : Verified (leaf row2 307600 500000 907350) 1 3 2048 :=
  ⟨(.split (.box 1 5 4096) (.box 1 7 4096) (.box 3 5 4096) (.box 3 7 4096)),by decide +kernel⟩

private theorem part2n684 : Verified (leaf row2 307600 500000 907350) 3 1 2048 :=
  ⟨(.split (.box 5 1 4096) (.box 5 3 4096) (.box 7 1 4096) (.box 7 3 4096)),by decide +kernel⟩

private theorem part2n686 : Verified (leaf row2 307600 500000 907350) 5 5 4096 :=
  ⟨(.split (.box 9 9 8192) (.box 9 11 8192) (.box 11 9 8192) (.box 11 11 8192)),by decide +kernel⟩

private theorem part2n687 : Verified (leaf row2 307600 500000 907350) 5 7 4096 :=
  ⟨(.split (.box 9 13 8192) (.box 9 15 8192) (.box 11 13 8192) (.split (.box 21 29 16384) (.box 21 31 16384) (.box 23 29 16384) (.box 23 31 16384))),by decide +kernel⟩

private theorem part2n688 : Verified (leaf row2 307600 500000 907350) 7 5 4096 :=
  ⟨(.split (.box 13 9 8192) (.box 13 11 8192) (.box 15 9 8192) (.box 15 11 8192)),by decide +kernel⟩

private theorem part2n690 : Verified (leaf row2 307600 500000 907350) 13 13 8192 :=
  ⟨(.split (.box 25 25 16384) (.box 25 27 16384) (.box 27 25 16384) (.split (.box 53 53 32768) (.box 53 55 32768) (.box 55 53 32768) (.box 55 55 32768))),by decide +kernel⟩

private theorem part2n691 : Verified (leaf row2 307600 500000 907350) 13 15 8192 :=
  ⟨(.split (.box 25 29 16384) (.box 25 31 16384) (.split (.box 53 57 32768) (.box 53 59 32768) (.box 55 57 32768) (.split (.box 109 117 65536) (.box 109 119 65536) (.box 111 117 65536) (.box 111 119 65536))) (.split (.box 53 61 32768) (.box 53 63 32768) (.box 55 61 32768) (.box 55 63 32768))),by decide +kernel⟩

private theorem part2n692 : Verified (leaf row2 307600 500000 907350) 15 13 8192 :=
  ⟨(.split (.box 29 25 16384) (.split (.box 57 53 32768) (.box 57 55 32768) (.box 59 53 32768) (.box 59 55 32768)) (.box 31 25 16384) (.box 31 27 16384)),by decide +kernel⟩

private theorem part2n695 : Verified (leaf row2 307600 500000 907350) 57 57 32768 :=
  ⟨(.split (.box 113 113 65536) (.box 113 115 65536) (.box 115 113 65536) (.split (.box 229 229 131072) (.box 229 231 131072) (.box 231 229 131072) (.box 231 231 131072))),by decide +kernel⟩

private theorem part2n696 : Verified (leaf row2 307600 500000 907350) 57 59 32768 :=
  ⟨(.split (.box 113 117 65536) (.box 113 119 65536) (.split (.box 229 233 131072) (.box 229 235 131072) (.box 231 233 131072) (.box 231 235 131072)) (.split (.box 229 237 131072) (.box 229 239 131072) (.box 231 237 131072) (.box 231 239 131072))),by decide +kernel⟩

private theorem part2n697 : Verified (leaf row2 307600 500000 907350) 59 57 32768 :=
  ⟨(.split (.box 117 113 65536) (.split (.box 233 229 131072) (.box 233 231 131072) (.box 235 229 131072) (.box 235 231 131072)) (.box 119 113 65536) (.box 119 115 65536)),by decide +kernel⟩

private theorem part2n698 : Verified (leaf row2 307600 500000 907350) 59 59 32768 :=
  ⟨(.split (.split (.box 233 233 131072) (.box 233 235 131072) (.box 235 233 131072) (.box 235 235 131072)) (.split (.box 233 237 131072) (.box 233 239 131072) (.box 235 237 131072) (.box 235 239 131072)) (.split (.box 237 233 131072) (.box 237 235 131072) (.box 239 233 131072) (.box 239 235 131072)) (.split (.box 237 237 131072) (.box 237 239 131072) (.box 239 237 131072) (.box 239 239 131072))),by decide +kernel⟩

private theorem part2n694 : Verified (leaf row2 307600 500000 907350) 29 29 16384 :=
  branch 29 29 16384 part2n695 part2n696 part2n697 part2n698

private theorem part2n699 : Verified (leaf row2 307600 500000 907350) 29 31 16384 :=
  ⟨(.split (.split (.box 113 121 65536) (.box 113 123 65536) (.box 115 121 65536) (.box 115 123 65536)) (.box 57 63 32768) (.split (.box 117 121 65536) (.box 117 123 65536) (.box 119 121 65536) (.box 119 123 65536)) (.box 59 63 32768)),by decide +kernel⟩

private theorem part2n700 : Verified (leaf row2 307600 500000 907350) 31 29 16384 :=
  ⟨(.split (.box 61 57 32768) (.split (.box 121 117 65536) (.box 121 119 65536) (.box 123 117 65536) (.box 123 119 65536)) (.box 63 57 32768) (.box 63 59 32768)),by decide +kernel⟩

private theorem part2n701 : Verified (leaf row2 307600 500000 907350) 31 31 16384 :=
  ⟨(.split (.split (.box 121 121 65536) (.box 121 123 65536) (.box 123 121 65536) (.box 123 123 65536)) (.box 61 63 32768) (.box 63 61 32768) (.box 63 63 32768)),by decide +kernel⟩

private theorem part2n693 : Verified (leaf row2 307600 500000 907350) 15 15 8192 :=
  branch 15 15 8192 part2n694 part2n699 part2n700 part2n701

private theorem part2n689 : Verified (leaf row2 307600 500000 907350) 7 7 4096 :=
  branch 7 7 4096 part2n690 part2n691 part2n692 part2n693

private theorem part2n685 : Verified (leaf row2 307600 500000 907350) 3 3 2048 :=
  branch 3 3 2048 part2n686 part2n687 part2n688 part2n689

private theorem part2n681 : Verified (leaf row2 307600 500000 907350) 1 1 1024 :=
  branch 1 1 1024 part2n682 part2n683 part2n684 part2n685

private theorem part2n703 : Verified (leaf row2 307600 500000 907350) 1 5 2048 :=
  ⟨(.split (.split (.box 1 17 8192) (.box 1 19 8192) (.box 3 17 8192) (.box 3 19 8192)) (.split (.box 1 21 8192) (.box 1 23 8192) (.box 3 21 8192) (.box 3 23 8192)) (.box 3 9 4096) (.box 3 11 4096)),by decide +kernel⟩

private theorem part2n704 : Verified (leaf row2 307600 500000 907350) 1 7 2048 :=
  ⟨(.split (.split (.box 1 25 8192) (.box 1 27 8192) (.box 3 25 8192) (.box 3 27 8192)) (.box 1 15 4096) (.box 3 13 4096) (.box 3 15 4096)),by decide +kernel⟩

private theorem part2n706 : Verified (leaf row2 307600 500000 907350) 5 9 4096 :=
  ⟨(.split (.box 9 17 8192) (.box 9 19 8192) (.box 11 17 8192) (.box 11 19 8192)),by decide +kernel⟩

private theorem part2n707 : Verified (leaf row2 307600 500000 907350) 5 11 4096 :=
  ⟨(.box 5 11 4096),by decide +kernel⟩

private theorem part2n708 : Verified (leaf row2 307600 500000 907350) 7 9 4096 :=
  ⟨(.split (.split (.box 25 33 16384) (.box 25 35 16384) (.box 27 33 16384) (.box 27 35 16384)) (.box 13 19 8192) (.split (.split (.box 57 65 32768) (.box 57 67 32768) (.box 59 65 32768) (.box 59 67 32768)) (.box 29 35 16384) (.box 31 33 16384) (.box 31 35 16384)) (.box 15 19 8192)),by decide +kernel⟩

private theorem part2n709 : Verified (leaf row2 307600 500000 907350) 7 11 4096 :=
  ⟨(.split (.box 13 21 8192) (.box 13 23 8192) (.box 15 21 8192) (.box 15 23 8192)),by decide +kernel⟩

private theorem part2n705 : Verified (leaf row2 307600 500000 907350) 3 5 2048 :=
  branch 3 5 2048 part2n706 part2n707 part2n708 part2n709

private theorem part2n710 : Verified (leaf row2 307600 500000 907350) 3 7 2048 :=
  ⟨(.split (.box 5 13 4096) (.box 5 15 4096) (.box 7 13 4096) (.box 7 15 4096)),by decide +kernel⟩

private theorem part2n702 : Verified (leaf row2 307600 500000 907350) 1 3 1024 :=
  branch 1 3 1024 part2n703 part2n704 part2n705 part2n710

private theorem part2n711 : Verified (leaf row2 307600 500000 907350) 3 1 1024 :=
  ⟨(.split (.box 5 1 2048) (.split (.box 9 5 4096) (.split (.box 17 13 8192) (.split (.box 33 29 16384) (.box 33 31 16384) (.box 35 29 16384) (.box 35 31 16384)) (.box 19 13 8192) (.box 19 15 8192)) (.box 11 5 4096) (.box 11 7 4096)) (.box 7 1 2048) (.box 7 3 2048)),by decide +kernel⟩

private theorem part2n713 : Verified (leaf row2 307600 500000 907350) 5 5 2048 :=
  ⟨(.split (.split (.split (.box 33 33 16384) (.box 33 35 16384) (.box 35 33 16384) (.box 35 35 16384)) (.box 17 19 8192) (.box 19 17 8192) (.box 19 19 8192)) (.split (.box 17 21 8192) (.box 17 23 8192) (.box 19 21 8192) (.box 19 23 8192)) (.split (.box 21 17 8192) (.box 21 19 8192) (.box 23 17 8192) (.box 23 19 8192)) (.box 11 11 4096)),by decide +kernel⟩

private theorem part2n714 : Verified (leaf row2 307600 500000 907350) 5 7 2048 :=
  ⟨(.split (.box 9 13 4096) (.box 9 15 4096) (.box 11 13 4096) (.box 11 15 4096)),by decide +kernel⟩

private theorem part2n715 : Verified (leaf row2 307600 500000 907350) 7 5 2048 :=
  ⟨(.split (.box 13 9 4096) (.box 13 11 4096) (.box 15 9 4096) (.box 15 11 4096)),by decide +kernel⟩

private theorem part2n716 : Verified (leaf row2 307600 500000 907350) 7 7 2048 :=
  ⟨(.split (.box 13 13 4096) (.box 13 15 4096) (.box 15 13 4096) (.box 15 15 4096)),by decide +kernel⟩

private theorem part2n712 : Verified (leaf row2 307600 500000 907350) 3 3 1024 :=
  branch 3 3 1024 part2n713 part2n714 part2n715 part2n716

private theorem part2n680 : Verified (leaf row2 307600 500000 907350) 1 1 512 :=
  branch 1 1 512 part2n681 part2n702 part2n711 part2n712

private theorem part2n718 : Verified (leaf row2 307600 500000 907350) 1 5 1024 :=
  ⟨(.split (.split (.box 1 17 4096) (.box 1 19 4096) (.box 3 17 4096) (.box 3 19 4096)) (.split (.box 1 21 4096) (.box 1 23 4096) (.box 3 21 4096) (.box 3 23 4096)) (.box 3 9 2048) (.box 3 11 2048)),by decide +kernel⟩

private theorem part2n719 : Verified (leaf row2 307600 500000 907350) 1 7 1024 :=
  ⟨(.split (.box 1 13 2048) (.box 1 15 2048) (.box 3 13 2048) (.box 3 15 2048)),by decide +kernel⟩

private theorem part2n720 : Verified (leaf row2 307600 500000 907350) 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem part2n721 : Verified (leaf row2 307600 500000 907350) 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem part2n717 : Verified (leaf row2 307600 500000 907350) 1 3 512 :=
  branch 1 3 512 part2n718 part2n719 part2n720 part2n721

private theorem part2n722 : Verified (leaf row2 307600 500000 907350) 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.split (.box 9 5 2048) (.box 9 7 2048) (.box 11 5 2048) (.box 11 7 2048)) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem part2n723 : Verified (leaf row2 307600 500000 907350) 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.box 5 7 1024) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem part2n679 : Verified (leaf row2 307600 500000 907350) 1 1 256 :=
  branch 1 1 256 part2n680 part2n717 part2n722 part2n723

private theorem part2n726 : Verified (leaf row2 307600 500000 907350) 1 9 1024 :=
  ⟨(.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)),by decide +kernel⟩

private theorem part2n727 : Verified (leaf row2 307600 500000 907350) 1 11 1024 :=
  ⟨(.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)),by decide +kernel⟩

private theorem part2n728 : Verified (leaf row2 307600 500000 907350) 3 9 1024 :=
  ⟨(.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)),by decide +kernel⟩

private theorem part2n729 : Verified (leaf row2 307600 500000 907350) 3 11 1024 :=
  ⟨(.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048)),by decide +kernel⟩

private theorem part2n725 : Verified (leaf row2 307600 500000 907350) 1 5 512 :=
  branch 1 5 512 part2n726 part2n727 part2n728 part2n729

private theorem part2n730 : Verified (leaf row2 307600 500000 907350) 1 7 512 :=
  ⟨(.split (.box 1 13 1024) (.box 1 15 1024) (.box 3 13 1024) (.box 3 15 1024)),by decide +kernel⟩

private theorem part2n731 : Verified (leaf row2 307600 500000 907350) 3 5 512 :=
  ⟨(.split (.box 5 9 1024) (.box 5 11 1024) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem part2n732 : Verified (leaf row2 307600 500000 907350) 3 7 512 :=
  ⟨(.split (.box 5 13 1024) (.box 5 15 1024) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem part2n724 : Verified (leaf row2 307600 500000 907350) 1 3 256 :=
  branch 1 3 256 part2n725 part2n730 part2n731 part2n732

private theorem part2n733 : Verified (leaf row2 307600 500000 907350) 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem part2n734 : Verified (leaf row2 307600 500000 907350) 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.split (.box 13 9 1024) (.box 13 11 1024) (.box 15 9 1024) (.box 15 11 1024)) (.split (.box 13 13 1024) (.box 13 15 1024) (.box 15 13 1024) (.box 15 15 1024))),by decide +kernel⟩

private theorem part2n678 : Verified (leaf row2 307600 500000 907350) 1 1 128 :=
  branch 1 1 128 part2n679 part2n724 part2n733 part2n734

private theorem part2n737 : Verified (leaf row2 307600 500000 907350) 1 9 512 :=
  ⟨(.split (.box 1 17 1024) (.box 1 19 1024) (.box 3 17 1024) (.box 3 19 1024)),by decide +kernel⟩

private theorem part2n738 : Verified (leaf row2 307600 500000 907350) 1 11 512 :=
  ⟨(.split (.box 1 21 1024) (.box 1 23 1024) (.box 3 21 1024) (.box 3 23 1024)),by decide +kernel⟩

private theorem part2n739 : Verified (leaf row2 307600 500000 907350) 3 9 512 :=
  ⟨(.split (.box 5 17 1024) (.box 5 19 1024) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem part2n740 : Verified (leaf row2 307600 500000 907350) 3 11 512 :=
  ⟨(.split (.box 5 21 1024) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem part2n736 : Verified (leaf row2 307600 500000 907350) 1 5 256 :=
  branch 1 5 256 part2n737 part2n738 part2n739 part2n740

private theorem part2n742 : Verified (leaf row2 307600 500000 907350) 1 13 512 :=
  ⟨(.split (.box 1 25 1024) (.box 1 27 1024) (.box 3 25 1024) (.box 3 27 1024)),by decide +kernel⟩

private theorem part2n743 : Verified (leaf row2 307600 500000 907350) 1 15 512 :=
  ⟨(.split (.box 1 29 1024) (.box 1 31 1024) (.box 3 29 1024) (.box 3 31 1024)),by decide +kernel⟩

private theorem part2n744 : Verified (leaf row2 307600 500000 907350) 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem part2n745 : Verified (leaf row2 307600 500000 907350) 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem part2n741 : Verified (leaf row2 307600 500000 907350) 1 7 256 :=
  branch 1 7 256 part2n742 part2n743 part2n744 part2n745

private theorem part2n746 : Verified (leaf row2 307600 500000 907350) 3 5 256 :=
  ⟨(.box 3 5 256),by decide +kernel⟩

private theorem part2n747 : Verified (leaf row2 307600 500000 907350) 3 7 256 :=
  ⟨(.box 3 7 256),by decide +kernel⟩

private theorem part2n735 : Verified (leaf row2 307600 500000 907350) 1 3 128 :=
  branch 1 3 128 part2n736 part2n741 part2n746 part2n747

private theorem part2n748 : Verified (leaf row2 307600 500000 907350) 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem part2n749 : Verified (leaf row2 307600 500000 907350) 3 3 128 :=
  ⟨(.box 3 3 128),by decide +kernel⟩

private theorem part2n677 : Verified (leaf row2 307600 500000 907350) 1 1 64 :=
  branch 1 1 64 part2n678 part2n735 part2n748 part2n749

private theorem part2n753 : Verified (leaf row2 307600 500000 907350) 1 17 512 :=
  ⟨(.split (.box 1 33 1024) (.box 1 35 1024) (.box 3 33 1024) (.box 3 35 1024)),by decide +kernel⟩

private theorem part2n754 : Verified (leaf row2 307600 500000 907350) 1 19 512 :=
  ⟨(.split (.box 1 37 1024) (.box 1 39 1024) (.box 3 37 1024) (.box 3 39 1024)),by decide +kernel⟩

private theorem part2n755 : Verified (leaf row2 307600 500000 907350) 3 17 512 :=
  ⟨(.split (.box 5 33 1024) (.box 5 35 1024) (.box 7 33 1024) (.box 7 35 1024)),by decide +kernel⟩

private theorem part2n756 : Verified (leaf row2 307600 500000 907350) 3 19 512 :=
  ⟨(.split (.box 5 37 1024) (.box 5 39 1024) (.box 7 37 1024) (.box 7 39 1024)),by decide +kernel⟩

private theorem part2n752 : Verified (leaf row2 307600 500000 907350) 1 9 256 :=
  branch 1 9 256 part2n753 part2n754 part2n755 part2n756

private theorem part2n758 : Verified (leaf row2 307600 500000 907350) 1 21 512 :=
  ⟨(.split (.box 1 41 1024) (.box 1 43 1024) (.box 3 41 1024) (.box 3 43 1024)),by decide +kernel⟩

private theorem part2n759 : Verified (leaf row2 307600 500000 907350) 1 23 512 :=
  ⟨(.split (.box 1 45 1024) (.box 1 47 1024) (.box 3 45 1024) (.box 3 47 1024)),by decide +kernel⟩

private theorem part2n760 : Verified (leaf row2 307600 500000 907350) 3 21 512 :=
  ⟨(.split (.box 5 41 1024) (.box 5 43 1024) (.box 7 41 1024) (.box 7 43 1024)),by decide +kernel⟩

private theorem part2n761 : Verified (leaf row2 307600 500000 907350) 3 23 512 :=
  ⟨(.split (.box 5 45 1024) (.box 5 47 1024) (.box 7 45 1024) (.box 7 47 1024)),by decide +kernel⟩

private theorem part2n757 : Verified (leaf row2 307600 500000 907350) 1 11 256 :=
  branch 1 11 256 part2n758 part2n759 part2n760 part2n761

private theorem part2n762 : Verified (leaf row2 307600 500000 907350) 3 9 256 :=
  ⟨(.box 3 9 256),by decide +kernel⟩

private theorem part2n763 : Verified (leaf row2 307600 500000 907350) 3 11 256 :=
  ⟨(.box 3 11 256),by decide +kernel⟩

private theorem part2n751 : Verified (leaf row2 307600 500000 907350) 1 5 128 :=
  branch 1 5 128 part2n752 part2n757 part2n762 part2n763

private theorem part2n764 : Verified (leaf row2 307600 500000 907350) 1 7 128 :=
  ⟨(.split (.box 1 13 256) (.box 1 15 256) (.box 3 13 256) (.box 3 15 256)),by decide +kernel⟩

private theorem part2n765 : Verified (leaf row2 307600 500000 907350) 3 5 128 :=
  ⟨(.box 3 5 128),by decide +kernel⟩

private theorem part2n766 : Verified (leaf row2 307600 500000 907350) 3 7 128 :=
  ⟨(.box 3 7 128),by decide +kernel⟩

private theorem part2n750 : Verified (leaf row2 307600 500000 907350) 1 3 64 :=
  branch 1 3 64 part2n751 part2n764 part2n765 part2n766

private theorem part2n767 : Verified (leaf row2 307600 500000 907350) 3 1 64 :=
  ⟨(.split (.box 5 1 128) (.box 5 3 128) (.box 7 1 128) (.box 7 3 128)),by decide +kernel⟩

private theorem part2n768 : Verified (leaf row2 307600 500000 907350) 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem part2n676 : Verified (leaf row2 307600 500000 907350) 1 1 32 :=
  branch 1 1 32 part2n677 part2n750 part2n767 part2n768

private theorem part2n769 : Verified (leaf row2 307600 500000 907350) 1 3 32 :=
  ⟨(.split (.split (.box 1 9 128) (.box 1 11 128) (.box 3 9 128) (.box 3 11 128)) (.box 1 7 64) (.box 3 5 64) (.box 3 7 64)),by decide +kernel⟩

private theorem part2n770 : Verified (leaf row2 307600 500000 907350) 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem part2n771 : Verified (leaf row2 307600 500000 907350) 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem part2n675 : Verified (leaf row2 307600 500000 907350) 1 1 16 :=
  branch 1 1 16 part2n676 part2n769 part2n770 part2n771

private theorem part2n772 : Verified (leaf row2 307600 500000 907350) 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem part2n773 : Verified (leaf row2 307600 500000 907350) 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem part2n774 : Verified (leaf row2 307600 500000 907350) 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem part2n674 : Verified (leaf row2 307600 500000 907350) 1 1 8 :=
  branch 1 1 8 part2n675 part2n772 part2n773 part2n774

private theorem part2n775 : Verified (leaf row2 307600 500000 907350) 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem part2n776 : Verified (leaf row2 307600 500000 907350) 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem part2n777 : Verified (leaf row2 307600 500000 907350) 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem part2n673 : Verified (leaf row2 307600 500000 907350) 1 1 4 :=
  branch 1 1 4 part2n674 part2n775 part2n776 part2n777

private theorem part2n778 : Verified (leaf row2 307600 500000 907350) 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem part2n779 : Verified (leaf row2 307600 500000 907350) 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem part2n780 : Verified (leaf row2 307600 500000 907350) 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem part2n672 : Verified (leaf row2 307600 500000 907350) 1 1 2 :=
  branch 1 1 2 part2n673 part2n778 part2n779 part2n780

private theorem part2n0 : Verified (leaf row2 307600 500000 907350) 0 0 1 :=
  branch 0 0 1 part2n1 part2n142 part2n651 part2n672

theorem checked2 : Verified (leaf row2 307600 500000 907350) 0 0 1 := part2n0

end Page.Twin
