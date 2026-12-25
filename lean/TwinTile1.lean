module

public import TwinCheck

@[expose] public section

open Page.Box
namespace Page.Twin

private theorem part1n2 : Verified (leaf row1 352000 547000 949850) (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem part1n3 : Verified (leaf row1 352000 547000 949850) (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem part1n4 : Verified (leaf row1 352000 547000 949850) (-1) (-3) 4 :=
  ⟨(.box (-1) (-3) 4),by decide +kernel⟩

private theorem part1n6 : Verified (leaf row1 352000 547000 949850) (-3) (-3) 8 :=
  ⟨(.box (-3) (-3) 8),by decide +kernel⟩

private theorem part1n8 : Verified (leaf row1 352000 547000 949850) (-7) (-3) 16 :=
  ⟨(.box (-7) (-3) 16),by decide +kernel⟩

private theorem part1n9 : Verified (leaf row1 352000 547000 949850) (-7) (-1) 16 :=
  ⟨(.box (-7) (-1) 16),by decide +kernel⟩

private theorem part1n10 : Verified (leaf row1 352000 547000 949850) (-5) (-3) 16 :=
  ⟨(.box (-5) (-3) 16),by decide +kernel⟩

private theorem part1n11 : Verified (leaf row1 352000 547000 949850) (-5) (-1) 16 :=
  ⟨(.split (.box (-11) (-3) 32) (.split (.box (-23) (-3) 64) (.box (-23) (-1) 64) (.box (-21) (-3) 64) (.box (-21) (-1) 64)) (.split (.box (-19) (-7) 64) (.box (-19) (-5) 64) (.box (-17) (-7) 64) (.box (-17) (-5) 64)) (.split (.box (-19) (-3) 64) (.box (-19) (-1) 64) (.box (-17) (-3) 64) (.box (-17) (-1) 64))),by decide +kernel⟩

private theorem part1n7 : Verified (leaf row1 352000 547000 949850) (-3) (-1) 8 :=
  branch (-3) (-1) 8 part1n8 part1n9 part1n10 part1n11

private theorem part1n12 : Verified (leaf row1 352000 547000 949850) (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.box (-3) (-5) 16) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem part1n15 : Verified (leaf row1 352000 547000 949850) (-7) (-7) 32 :=
  ⟨(.box (-7) (-7) 32),by decide +kernel⟩

private theorem part1n16 : Verified (leaf row1 352000 547000 949850) (-7) (-5) 32 :=
  ⟨(.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)),by decide +kernel⟩

private theorem part1n17 : Verified (leaf row1 352000 547000 949850) (-5) (-7) 32 :=
  ⟨(.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)),by decide +kernel⟩

private theorem part1n18 : Verified (leaf row1 352000 547000 949850) (-5) (-5) 32 :=
  ⟨(.split (.box (-11) (-11) 64) (.split (.box (-23) (-19) 128) (.box (-23) (-17) 128) (.box (-21) (-19) 128) (.box (-21) (-17) 128)) (.split (.box (-19) (-23) 128) (.box (-19) (-21) 128) (.box (-17) (-23) 128) (.box (-17) (-21) 128)) (.split (.box (-19) (-19) 128) (.box (-19) (-17) 128) (.box (-17) (-19) 128) (.box (-17) (-17) 128))),by decide +kernel⟩

private theorem part1n14 : Verified (leaf row1 352000 547000 949850) (-3) (-3) 16 :=
  branch (-3) (-3) 16 part1n15 part1n16 part1n17 part1n18

private theorem part1n20 : Verified (leaf row1 352000 547000 949850) (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.box (-15) (-5) 64) (.box (-13) (-7) 64) (.box (-13) (-5) 64)),by decide +kernel⟩

private theorem part1n21 : Verified (leaf row1 352000 547000 949850) (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.box (-13) (-3) 64) (.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128))),by decide +kernel⟩

private theorem part1n23 : Verified (leaf row1 352000 547000 949850) (-11) (-7) 64 :=
  ⟨(.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)),by decide +kernel⟩

private theorem part1n24 : Verified (leaf row1 352000 547000 949850) (-11) (-5) 64 :=
  ⟨(.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)),by decide +kernel⟩

private theorem part1n25 : Verified (leaf row1 352000 547000 949850) (-9) (-7) 64 :=
  ⟨(.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)),by decide +kernel⟩

private theorem part1n26 : Verified (leaf row1 352000 547000 949850) (-9) (-5) 64 :=
  ⟨(.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128)),by decide +kernel⟩

private theorem part1n22 : Verified (leaf row1 352000 547000 949850) (-5) (-3) 32 :=
  branch (-5) (-3) 32 part1n23 part1n24 part1n25 part1n26

private theorem part1n28 : Verified (leaf row1 352000 547000 949850) (-11) (-3) 64 :=
  ⟨(.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)),by decide +kernel⟩

private theorem part1n29 : Verified (leaf row1 352000 547000 949850) (-11) (-1) 64 :=
  ⟨(.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem part1n30 : Verified (leaf row1 352000 547000 949850) (-9) (-3) 64 :=
  ⟨(.split (.box (-19) (-7) 128) (.box (-19) (-5) 128) (.box (-17) (-7) 128) (.box (-17) (-5) 128)),by decide +kernel⟩

private theorem part1n31 : Verified (leaf row1 352000 547000 949850) (-9) (-1) 64 :=
  ⟨(.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.box (-17) (-3) 128) (.box (-17) (-1) 128)),by decide +kernel⟩

private theorem part1n27 : Verified (leaf row1 352000 547000 949850) (-5) (-1) 32 :=
  branch (-5) (-1) 32 part1n28 part1n29 part1n30 part1n31

private theorem part1n19 : Verified (leaf row1 352000 547000 949850) (-3) (-1) 16 :=
  branch (-3) (-1) 16 part1n20 part1n21 part1n22 part1n27

private theorem part1n32 : Verified (leaf row1 352000 547000 949850) (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem part1n35 : Verified (leaf row1 352000 547000 949850) (-7) (-7) 64 :=
  ⟨(.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)),by decide +kernel⟩

private theorem part1n36 : Verified (leaf row1 352000 547000 949850) (-7) (-5) 64 :=
  ⟨(.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)),by decide +kernel⟩

private theorem part1n37 : Verified (leaf row1 352000 547000 949850) (-5) (-7) 64 :=
  ⟨(.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)),by decide +kernel⟩

private theorem part1n38 : Verified (leaf row1 352000 547000 949850) (-5) (-5) 64 :=
  ⟨(.split (.split (.box (-23) (-23) 256) (.box (-23) (-21) 256) (.box (-21) (-23) 256) (.box (-21) (-21) 256)) (.split (.box (-23) (-19) 256) (.box (-23) (-17) 256) (.box (-21) (-19) 256) (.box (-21) (-17) 256)) (.split (.box (-19) (-23) 256) (.box (-19) (-21) 256) (.box (-17) (-23) 256) (.box (-17) (-21) 256)) (.split (.box (-19) (-19) 256) (.box (-19) (-17) 256) (.box (-17) (-19) 256) (.box (-17) (-17) 256))),by decide +kernel⟩

private theorem part1n34 : Verified (leaf row1 352000 547000 949850) (-3) (-3) 32 :=
  branch (-3) (-3) 32 part1n35 part1n36 part1n37 part1n38

private theorem part1n40 : Verified (leaf row1 352000 547000 949850) (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.box (-15) (-5) 128) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem part1n41 : Verified (leaf row1 352000 547000 949850) (-7) (-1) 64 :=
  ⟨(.split (.box (-15) (-3) 128) (.box (-15) (-1) 128) (.box (-13) (-3) 128) (.box (-13) (-1) 128)),by decide +kernel⟩

private theorem part1n43 : Verified (leaf row1 352000 547000 949850) (-11) (-7) 128 :=
  ⟨(.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)),by decide +kernel⟩

private theorem part1n44 : Verified (leaf row1 352000 547000 949850) (-11) (-5) 128 :=
  ⟨(.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)),by decide +kernel⟩

private theorem part1n45 : Verified (leaf row1 352000 547000 949850) (-9) (-7) 128 :=
  ⟨(.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)),by decide +kernel⟩

private theorem part1n46 : Verified (leaf row1 352000 547000 949850) (-9) (-5) 128 :=
  ⟨(.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.split (.box (-35) (-19) 512) (.box (-35) (-17) 512) (.box (-33) (-19) 512) (.box (-33) (-17) 512))),by decide +kernel⟩

private theorem part1n42 : Verified (leaf row1 352000 547000 949850) (-5) (-3) 64 :=
  branch (-5) (-3) 64 part1n43 part1n44 part1n45 part1n46

private theorem part1n48 : Verified (leaf row1 352000 547000 949850) (-11) (-3) 128 :=
  ⟨(.split (.box (-23) (-7) 256) (.box (-23) (-5) 256) (.box (-21) (-7) 256) (.box (-21) (-5) 256)),by decide +kernel⟩

private theorem part1n49 : Verified (leaf row1 352000 547000 949850) (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem part1n50 : Verified (leaf row1 352000 547000 949850) (-9) (-3) 128 :=
  ⟨(.split (.box (-19) (-7) 256) (.box (-19) (-5) 256) (.box (-17) (-7) 256) (.box (-17) (-5) 256)),by decide +kernel⟩

private theorem part1n51 : Verified (leaf row1 352000 547000 949850) (-9) (-1) 128 :=
  ⟨(.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.box (-17) (-3) 256) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem part1n47 : Verified (leaf row1 352000 547000 949850) (-5) (-1) 64 :=
  branch (-5) (-1) 64 part1n48 part1n49 part1n50 part1n51

private theorem part1n39 : Verified (leaf row1 352000 547000 949850) (-3) (-1) 32 :=
  branch (-3) (-1) 32 part1n40 part1n41 part1n42 part1n47

private theorem part1n52 : Verified (leaf row1 352000 547000 949850) (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem part1n55 : Verified (leaf row1 352000 547000 949850) (-7) (-7) 128 :=
  ⟨(.split (.split (.box (-31) (-31) 512) (.box (-31) (-29) 512) (.box (-29) (-31) 512) (.box (-29) (-29) 512)) (.split (.box (-31) (-27) 512) (.box (-31) (-25) 512) (.box (-29) (-27) 512) (.box (-29) (-25) 512)) (.split (.box (-27) (-31) 512) (.box (-27) (-29) 512) (.box (-25) (-31) 512) (.box (-25) (-29) 512)) (.split (.box (-27) (-27) 512) (.box (-27) (-25) 512) (.box (-25) (-27) 512) (.box (-25) (-25) 512))),by decide +kernel⟩

private theorem part1n57 : Verified (leaf row1 352000 547000 949850) (-15) (-11) 256 :=
  ⟨(.split (.box (-31) (-23) 512) (.box (-31) (-21) 512) (.box (-29) (-23) 512) (.box (-29) (-21) 512)),by decide +kernel⟩

private theorem part1n58 : Verified (leaf row1 352000 547000 949850) (-15) (-9) 256 :=
  ⟨(.split (.box (-31) (-19) 512) (.box (-31) (-17) 512) (.box (-29) (-19) 512) (.box (-29) (-17) 512)),by decide +kernel⟩

private theorem part1n59 : Verified (leaf row1 352000 547000 949850) (-13) (-11) 256 :=
  ⟨(.split (.box (-27) (-23) 512) (.box (-27) (-21) 512) (.box (-25) (-23) 512) (.box (-25) (-21) 512)),by decide +kernel⟩

private theorem part1n60 : Verified (leaf row1 352000 547000 949850) (-13) (-9) 256 :=
  ⟨(.split (.box (-27) (-19) 512) (.box (-27) (-17) 512) (.box (-25) (-19) 512) (.box (-25) (-17) 512)),by decide +kernel⟩

private theorem part1n56 : Verified (leaf row1 352000 547000 949850) (-7) (-5) 128 :=
  branch (-7) (-5) 128 part1n57 part1n58 part1n59 part1n60

private theorem part1n61 : Verified (leaf row1 352000 547000 949850) (-5) (-7) 128 :=
  ⟨(.split (.box (-11) (-15) 256) (.split (.box (-23) (-27) 512) (.box (-23) (-25) 512) (.box (-21) (-27) 512) (.box (-21) (-25) 512)) (.box (-9) (-15) 256) (.box (-9) (-13) 256)),by decide +kernel⟩

private theorem part1n62 : Verified (leaf row1 352000 547000 949850) (-5) (-5) 128 :=
  ⟨(.split (.split (.box (-23) (-23) 512) (.box (-23) (-21) 512) (.box (-21) (-23) 512) (.box (-21) (-21) 512)) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256)),by decide +kernel⟩

private theorem part1n54 : Verified (leaf row1 352000 547000 949850) (-3) (-3) 64 :=
  branch (-3) (-3) 64 part1n55 part1n56 part1n61 part1n62

private theorem part1n65 : Verified (leaf row1 352000 547000 949850) (-15) (-7) 256 :=
  ⟨(.split (.box (-31) (-15) 512) (.box (-31) (-13) 512) (.box (-29) (-15) 512) (.box (-29) (-13) 512)),by decide +kernel⟩

private theorem part1n66 : Verified (leaf row1 352000 547000 949850) (-15) (-5) 256 :=
  ⟨(.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)),by decide +kernel⟩

private theorem part1n68 : Verified (leaf row1 352000 547000 949850) (-27) (-15) 512 :=
  ⟨(.split (.box (-55) (-31) 1024) (.box (-55) (-29) 1024) (.box (-53) (-31) 1024) (.box (-53) (-29) 1024)),by decide +kernel⟩

private theorem part1n69 : Verified (leaf row1 352000 547000 949850) (-27) (-13) 512 :=
  ⟨(.split (.box (-55) (-27) 1024) (.box (-55) (-25) 1024) (.box (-53) (-27) 1024) (.box (-53) (-25) 1024)),by decide +kernel⟩

private theorem part1n70 : Verified (leaf row1 352000 547000 949850) (-25) (-15) 512 :=
  ⟨(.split (.box (-51) (-31) 1024) (.box (-51) (-29) 1024) (.box (-49) (-31) 1024) (.box (-49) (-29) 1024)),by decide +kernel⟩

private theorem part1n71 : Verified (leaf row1 352000 547000 949850) (-25) (-13) 512 :=
  ⟨(.split (.box (-51) (-27) 1024) (.box (-51) (-25) 1024) (.box (-49) (-27) 1024) (.split (.box (-99) (-51) 2048) (.box (-99) (-49) 2048) (.box (-97) (-51) 2048) (.box (-97) (-49) 2048))),by decide +kernel⟩

private theorem part1n67 : Verified (leaf row1 352000 547000 949850) (-13) (-7) 256 :=
  branch (-13) (-7) 256 part1n68 part1n69 part1n70 part1n71

private theorem part1n73 : Verified (leaf row1 352000 547000 949850) (-27) (-11) 512 :=
  ⟨(.split (.box (-55) (-23) 1024) (.box (-55) (-21) 1024) (.box (-53) (-23) 1024) (.box (-53) (-21) 1024)),by decide +kernel⟩

private theorem part1n74 : Verified (leaf row1 352000 547000 949850) (-27) (-9) 512 :=
  ⟨(.split (.box (-55) (-19) 1024) (.box (-55) (-17) 1024) (.box (-53) (-19) 1024) (.box (-53) (-17) 1024)),by decide +kernel⟩

private theorem part1n76 : Verified (leaf row1 352000 547000 949850) (-51) (-23) 1024 :=
  ⟨(.split (.box (-103) (-47) 2048) (.box (-103) (-45) 2048) (.box (-101) (-47) 2048) (.box (-101) (-45) 2048)),by decide +kernel⟩

private theorem part1n77 : Verified (leaf row1 352000 547000 949850) (-51) (-21) 1024 :=
  ⟨(.split (.box (-103) (-43) 2048) (.box (-103) (-41) 2048) (.box (-101) (-43) 2048) (.box (-101) (-41) 2048)),by decide +kernel⟩

private theorem part1n79 : Verified (leaf row1 352000 547000 949850) (-99) (-47) 2048 :=
  ⟨(.box (-99) (-47) 2048),by decide +kernel⟩

private theorem part1n80 : Verified (leaf row1 352000 547000 949850) (-99) (-45) 2048 :=
  ⟨(.box (-99) (-45) 2048),by decide +kernel⟩

private theorem part1n81 : Verified (leaf row1 352000 547000 949850) (-97) (-47) 2048 :=
  ⟨(.split (.box (-195) (-95) 4096) (.box (-195) (-93) 4096) (.box (-193) (-95) 4096) (.box (-193) (-93) 4096)),by decide +kernel⟩

private theorem part1n82 : Verified (leaf row1 352000 547000 949850) (-97) (-45) 2048 :=
  ⟨(.split (.box (-195) (-91) 4096) (.box (-195) (-89) 4096) (.split (.box (-387) (-183) 8192) (.box (-387) (-181) 8192) (.box (-385) (-183) 8192) (.box (-385) (-181) 8192)) (.split (.box (-387) (-179) 8192) (.box (-387) (-177) 8192) (.box (-385) (-179) 8192) (.box (-385) (-177) 8192))),by decide +kernel⟩

private theorem part1n78 : Verified (leaf row1 352000 547000 949850) (-49) (-23) 1024 :=
  branch (-49) (-23) 1024 part1n79 part1n80 part1n81 part1n82

private theorem part1n83 : Verified (leaf row1 352000 547000 949850) (-49) (-21) 1024 :=
  ⟨(.split (.box (-99) (-43) 2048) (.box (-99) (-41) 2048) (.split (.box (-195) (-87) 4096) (.box (-195) (-85) 4096) (.split (.box (-387) (-175) 8192) (.box (-387) (-173) 8192) (.box (-385) (-175) 8192) (.box (-385) (-173) 8192)) (.box (-193) (-85) 4096)) (.split (.box (-195) (-83) 4096) (.box (-195) (-81) 4096) (.box (-193) (-83) 4096) (.box (-193) (-81) 4096))),by decide +kernel⟩

private theorem part1n75 : Verified (leaf row1 352000 547000 949850) (-25) (-11) 512 :=
  branch (-25) (-11) 512 part1n76 part1n77 part1n78 part1n83

private theorem part1n84 : Verified (leaf row1 352000 547000 949850) (-25) (-9) 512 :=
  ⟨(.split (.box (-51) (-19) 1024) (.box (-51) (-17) 1024) (.split (.box (-99) (-39) 2048) (.box (-99) (-37) 2048) (.box (-97) (-39) 2048) (.box (-97) (-37) 2048)) (.box (-49) (-17) 1024)),by decide +kernel⟩

private theorem part1n72 : Verified (leaf row1 352000 547000 949850) (-13) (-5) 256 :=
  branch (-13) (-5) 256 part1n73 part1n74 part1n75 part1n84

private theorem part1n64 : Verified (leaf row1 352000 547000 949850) (-7) (-3) 128 :=
  branch (-7) (-3) 128 part1n65 part1n66 part1n67 part1n72

private theorem part1n86 : Verified (leaf row1 352000 547000 949850) (-15) (-3) 256 :=
  ⟨(.split (.box (-31) (-7) 512) (.box (-31) (-5) 512) (.box (-29) (-7) 512) (.box (-29) (-5) 512)),by decide +kernel⟩

private theorem part1n87 : Verified (leaf row1 352000 547000 949850) (-15) (-1) 256 :=
  ⟨(.split (.box (-31) (-3) 512) (.box (-31) (-1) 512) (.box (-29) (-3) 512) (.box (-29) (-1) 512)),by decide +kernel⟩

private theorem part1n88 : Verified (leaf row1 352000 547000 949850) (-13) (-3) 256 :=
  ⟨(.split (.box (-27) (-7) 512) (.box (-27) (-5) 512) (.split (.box (-51) (-15) 1024) (.box (-51) (-13) 1024) (.box (-49) (-15) 1024) (.box (-49) (-13) 1024)) (.box (-25) (-5) 512)),by decide +kernel⟩

private theorem part1n89 : Verified (leaf row1 352000 547000 949850) (-13) (-1) 256 :=
  ⟨(.split (.box (-27) (-3) 512) (.box (-27) (-1) 512) (.box (-25) (-3) 512) (.box (-25) (-1) 512)),by decide +kernel⟩

private theorem part1n85 : Verified (leaf row1 352000 547000 949850) (-7) (-1) 128 :=
  branch (-7) (-1) 128 part1n86 part1n87 part1n88 part1n89

private theorem part1n91 : Verified (leaf row1 352000 547000 949850) (-11) (-7) 256 :=
  ⟨(.split (.box (-23) (-15) 512) (.split (.box (-47) (-27) 1024) (.split (.box (-95) (-51) 2048) (.box (-95) (-49) 2048) (.box (-93) (-51) 2048) (.box (-93) (-49) 2048)) (.box (-45) (-27) 1024) (.box (-45) (-25) 1024)) (.box (-21) (-15) 512) (.box (-21) (-13) 512)),by decide +kernel⟩

private theorem part1n95 : Verified (leaf row1 352000 547000 949850) (-95) (-47) 2048 :=
  ⟨(.split (.box (-191) (-95) 4096) (.box (-191) (-93) 4096) (.box (-189) (-95) 4096) (.box (-189) (-93) 4096)),by decide +kernel⟩

private theorem part1n97 : Verified (leaf row1 352000 547000 949850) (-191) (-91) 4096 :=
  ⟨(.split (.box (-383) (-183) 8192) (.box (-383) (-181) 8192) (.box (-381) (-183) 8192) (.split (.box (-763) (-363) 16384) (.box (-763) (-361) 16384) (.box (-761) (-363) 16384) (.box (-761) (-361) 16384))),by decide +kernel⟩

private theorem part1n99 : Verified (leaf row1 352000 547000 949850) (-383) (-179) 8192 :=
  ⟨(.split (.box (-767) (-359) 16384) (.box (-767) (-357) 16384) (.box (-765) (-359) 16384) (.split (.box (-1531) (-715) 32768) (.box (-1531) (-713) 32768) (.box (-1529) (-715) 32768) (.box (-1529) (-713) 32768))),by decide +kernel⟩

private theorem part1n100 : Verified (leaf row1 352000 547000 949850) (-383) (-177) 8192 :=
  ⟨(.split (.box (-767) (-355) 16384) (.box (-767) (-353) 16384) (.split (.box (-1531) (-711) 32768) (.box (-1531) (-709) 32768) (.box (-1529) (-711) 32768) (.box (-1529) (-709) 32768)) (.split (.box (-1531) (-707) 32768) (.box (-1531) (-705) 32768) (.box (-1529) (-707) 32768) (.box (-1529) (-705) 32768))),by decide +kernel⟩

private theorem part1n101 : Verified (leaf row1 352000 547000 949850) (-381) (-179) 8192 :=
  ⟨(.split (.box (-763) (-359) 16384) (.split (.box (-1527) (-715) 32768) (.box (-1527) (-713) 32768) (.box (-1525) (-715) 32768) (.box (-1525) (-713) 32768)) (.box (-761) (-359) 16384) (.box (-761) (-357) 16384)),by decide +kernel⟩

private theorem part1n104 : Verified (leaf row1 352000 547000 949850) (-1527) (-711) 32768 :=
  ⟨(.split (.box (-3055) (-1423) 65536) (.box (-3055) (-1421) 65536) (.box (-3053) (-1423) 65536) (.box (-3053) (-1421) 65536)),by decide +kernel⟩

private theorem part1n105 : Verified (leaf row1 352000 547000 949850) (-1527) (-709) 32768 :=
  ⟨(.split (.box (-3055) (-1419) 65536) (.box (-3055) (-1417) 65536) (.box (-3053) (-1419) 65536) (.split (.box (-6107) (-2835) 131072) (.box (-6107) (-2833) 131072) (.box (-6105) (-2835) 131072) (.box (-6105) (-2833) 131072))),by decide +kernel⟩

private theorem part1n106 : Verified (leaf row1 352000 547000 949850) (-1525) (-711) 32768 :=
  ⟨(.split (.box (-3051) (-1423) 65536) (.box (-3051) (-1421) 65536) (.box (-3049) (-1423) 65536) (.box (-3049) (-1421) 65536)),by decide +kernel⟩

private theorem part1n107 : Verified (leaf row1 352000 547000 949850) (-1525) (-709) 32768 :=
  ⟨(.split (.box (-3051) (-1419) 65536) (.split (.box (-6103) (-2835) 131072) (.box (-6103) (-2833) 131072) (.box (-6101) (-2835) 131072) (.box (-6101) (-2833) 131072)) (.box (-3049) (-1419) 65536) (.split (.box (-6099) (-2835) 131072) (.box (-6099) (-2833) 131072) (.box (-6097) (-2835) 131072) (.box (-6097) (-2833) 131072))),by decide +kernel⟩

private theorem part1n103 : Verified (leaf row1 352000 547000 949850) (-763) (-355) 16384 :=
  branch (-763) (-355) 16384 part1n104 part1n105 part1n106 part1n107

private theorem part1n109 : Verified (leaf row1 352000 547000 949850) (-1527) (-707) 32768 :=
  ⟨(.split (.box (-3055) (-1415) 65536) (.box (-3055) (-1413) 65536) (.split (.box (-6107) (-2831) 131072) (.box (-6107) (-2829) 131072) (.box (-6105) (-2831) 131072) (.box (-6105) (-2829) 131072)) (.split (.box (-6107) (-2827) 131072) (.box (-6107) (-2825) 131072) (.box (-6105) (-2827) 131072) (.box (-6105) (-2825) 131072))),by decide +kernel⟩

private theorem part1n110 : Verified (leaf row1 352000 547000 949850) (-1527) (-705) 32768 :=
  ⟨(.split (.box (-3055) (-1411) 65536) (.box (-3055) (-1409) 65536) (.box (-3053) (-1411) 65536) (.box (-3053) (-1409) 65536)),by decide +kernel⟩

private theorem part1n113 : Verified (leaf row1 352000 547000 949850) (-6103) (-2831) 131072 :=
  ⟨(.split (.box (-12207) (-5663) 262144) (.box (-12207) (-5661) 262144) (.box (-12205) (-5663) 262144) (.box (-12205) (-5661) 262144)),by decide +kernel⟩

private theorem part1n114 : Verified (leaf row1 352000 547000 949850) (-6103) (-2829) 131072 :=
  ⟨(.split (.box (-12207) (-5659) 262144) (.box (-12207) (-5657) 262144) (.split (.box (-24411) (-11319) 524288) (.box (-24411) (-11317) 524288) (.box (-24409) (-11319) 524288) (.box (-24409) (-11317) 524288)) (.split (.box (-24411) (-11315) 524288) (.box (-24411) (-11313) 524288) (.box (-24409) (-11315) 524288) (.box (-24409) (-11313) 524288))),by decide +kernel⟩

private theorem part1n115 : Verified (leaf row1 352000 547000 949850) (-6101) (-2831) 131072 :=
  ⟨(.split (.box (-12203) (-5663) 262144) (.split (.box (-24407) (-11323) 524288) (.box (-24407) (-11321) 524288) (.box (-24405) (-11323) 524288) (.box (-24405) (-11321) 524288)) (.box (-12201) (-5663) 262144) (.box (-12201) (-5661) 262144)),by decide +kernel⟩

private theorem part1n117 : Verified (leaf row1 352000 547000 949850) (-12203) (-5659) 262144 :=
  ⟨(.split (.box (-24407) (-11319) 524288) (.box (-24407) (-11317) 524288) (.box (-24405) (-11319) 524288) (.box (-24405) (-11317) 524288)),by decide +kernel⟩

private theorem part1n118 : Verified (leaf row1 352000 547000 949850) (-12203) (-5657) 262144 :=
  ⟨(.split (.box (-24407) (-11315) 524288) (.split (.box (-48815) (-22627) 1048576) (.box (-48815) (-22625) 1048576) (.box (-48813) (-22627) 1048576) (.box (-48813) (-22625) 1048576)) (.split (.box (-48811) (-22631) 1048576) (.box (-48811) (-22629) 1048576) (.box (-48809) (-22631) 1048576) (.box (-48809) (-22629) 1048576)) (.box (-24405) (-11313) 524288)),by decide +kernel⟩

private theorem part1n119 : Verified (leaf row1 352000 547000 949850) (-12201) (-5659) 262144 :=
  ⟨(.split (.box (-24403) (-11319) 524288) (.box (-24403) (-11317) 524288) (.box (-24401) (-11319) 524288) (.box (-24401) (-11317) 524288)),by decide +kernel⟩

private theorem part1n120 : Verified (leaf row1 352000 547000 949850) (-12201) (-5657) 262144 :=
  ⟨(.split (.box (-24403) (-11315) 524288) (.box (-24403) (-11313) 524288) (.box (-24401) (-11315) 524288) (.box (-24401) (-11313) 524288)),by decide +kernel⟩

private theorem part1n116 : Verified (leaf row1 352000 547000 949850) (-6101) (-2829) 131072 :=
  branch (-6101) (-2829) 131072 part1n117 part1n118 part1n119 part1n120

private theorem part1n112 : Verified (leaf row1 352000 547000 949850) (-3051) (-1415) 65536 :=
  branch (-3051) (-1415) 65536 part1n113 part1n114 part1n115 part1n116

private theorem part1n122 : Verified (leaf row1 352000 547000 949850) (-6103) (-2827) 131072 :=
  ⟨(.split (.box (-12207) (-5655) 262144) (.box (-12207) (-5653) 262144) (.split (.box (-24411) (-11311) 524288) (.box (-24411) (-11309) 524288) (.box (-24409) (-11311) 524288) (.box (-24409) (-11309) 524288)) (.box (-12205) (-5653) 262144)),by decide +kernel⟩

private theorem part1n123 : Verified (leaf row1 352000 547000 949850) (-6103) (-2825) 131072 :=
  ⟨(.box (-6103) (-2825) 131072),by decide +kernel⟩

private theorem part1n124 : Verified (leaf row1 352000 547000 949850) (-6101) (-2827) 131072 :=
  ⟨(.split (.split (.box (-24407) (-11311) 524288) (.box (-24407) (-11309) 524288) (.box (-24405) (-11311) 524288) (.box (-24405) (-11309) 524288)) (.box (-12203) (-5653) 262144) (.split (.box (-24403) (-11311) 524288) (.box (-24403) (-11309) 524288) (.box (-24401) (-11311) 524288) (.box (-24401) (-11309) 524288)) (.box (-12201) (-5653) 262144)),by decide +kernel⟩

private theorem part1n125 : Verified (leaf row1 352000 547000 949850) (-6101) (-2825) 131072 :=
  ⟨(.split (.box (-12203) (-5651) 262144) (.box (-12203) (-5649) 262144) (.box (-12201) (-5651) 262144) (.box (-12201) (-5649) 262144)),by decide +kernel⟩

private theorem part1n121 : Verified (leaf row1 352000 547000 949850) (-3051) (-1413) 65536 :=
  branch (-3051) (-1413) 65536 part1n122 part1n123 part1n124 part1n125

private theorem part1n126 : Verified (leaf row1 352000 547000 949850) (-3049) (-1415) 65536 :=
  ⟨(.split (.box (-6099) (-2831) 131072) (.split (.box (-12199) (-5659) 262144) (.box (-12199) (-5657) 262144) (.box (-12197) (-5659) 262144) (.box (-12197) (-5657) 262144)) (.box (-6097) (-2831) 131072) (.box (-6097) (-2829) 131072)),by decide +kernel⟩

private theorem part1n127 : Verified (leaf row1 352000 547000 949850) (-3049) (-1413) 65536 :=
  ⟨(.split (.split (.box (-12199) (-5655) 262144) (.box (-12199) (-5653) 262144) (.box (-12197) (-5655) 262144) (.box (-12197) (-5653) 262144)) (.box (-6099) (-2825) 131072) (.box (-6097) (-2827) 131072) (.box (-6097) (-2825) 131072)),by decide +kernel⟩

private theorem part1n111 : Verified (leaf row1 352000 547000 949850) (-1525) (-707) 32768 :=
  branch (-1525) (-707) 32768 part1n112 part1n121 part1n126 part1n127

private theorem part1n128 : Verified (leaf row1 352000 547000 949850) (-1525) (-705) 32768 :=
  ⟨(.split (.split (.box (-6103) (-2823) 131072) (.box (-6103) (-2821) 131072) (.box (-6101) (-2823) 131072) (.box (-6101) (-2821) 131072)) (.box (-3051) (-1409) 65536) (.split (.box (-6099) (-2823) 131072) (.box (-6099) (-2821) 131072) (.box (-6097) (-2823) 131072) (.box (-6097) (-2821) 131072)) (.box (-3049) (-1409) 65536)),by decide +kernel⟩

private theorem part1n108 : Verified (leaf row1 352000 547000 949850) (-763) (-353) 16384 :=
  branch (-763) (-353) 16384 part1n109 part1n110 part1n111 part1n128

private theorem part1n129 : Verified (leaf row1 352000 547000 949850) (-761) (-355) 16384 :=
  ⟨(.split (.box (-1523) (-711) 32768) (.split (.box (-3047) (-1419) 65536) (.box (-3047) (-1417) 65536) (.box (-3045) (-1419) 65536) (.box (-3045) (-1417) 65536)) (.box (-1521) (-711) 32768) (.box (-1521) (-709) 32768)),by decide +kernel⟩

private theorem part1n130 : Verified (leaf row1 352000 547000 949850) (-761) (-353) 16384 :=
  ⟨(.split (.split (.box (-3047) (-1415) 65536) (.box (-3047) (-1413) 65536) (.box (-3045) (-1415) 65536) (.box (-3045) (-1413) 65536)) (.split (.box (-3047) (-1411) 65536) (.box (-3047) (-1409) 65536) (.box (-3045) (-1411) 65536) (.box (-3045) (-1409) 65536)) (.box (-1521) (-707) 32768) (.box (-1521) (-705) 32768)),by decide +kernel⟩

private theorem part1n102 : Verified (leaf row1 352000 547000 949850) (-381) (-177) 8192 :=
  branch (-381) (-177) 8192 part1n103 part1n108 part1n129 part1n130

private theorem part1n98 : Verified (leaf row1 352000 547000 949850) (-191) (-89) 4096 :=
  branch (-191) (-89) 4096 part1n99 part1n100 part1n101 part1n102

private theorem part1n131 : Verified (leaf row1 352000 547000 949850) (-189) (-91) 4096 :=
  ⟨(.split (.box (-379) (-183) 8192) (.box (-379) (-181) 8192) (.box (-377) (-183) 8192) (.box (-377) (-181) 8192)),by decide +kernel⟩

private theorem part1n132 : Verified (leaf row1 352000 547000 949850) (-189) (-89) 4096 :=
  ⟨(.split (.split (.box (-759) (-359) 16384) (.box (-759) (-357) 16384) (.box (-757) (-359) 16384) (.box (-757) (-357) 16384)) (.split (.box (-759) (-355) 16384) (.box (-759) (-353) 16384) (.box (-757) (-355) 16384) (.box (-757) (-353) 16384)) (.box (-377) (-179) 8192) (.box (-377) (-177) 8192)),by decide +kernel⟩

private theorem part1n96 : Verified (leaf row1 352000 547000 949850) (-95) (-45) 2048 :=
  branch (-95) (-45) 2048 part1n97 part1n98 part1n131 part1n132

private theorem part1n133 : Verified (leaf row1 352000 547000 949850) (-93) (-47) 2048 :=
  ⟨(.box (-93) (-47) 2048),by decide +kernel⟩

private theorem part1n134 : Verified (leaf row1 352000 547000 949850) (-93) (-45) 2048 :=
  ⟨(.split (.box (-187) (-91) 4096) (.box (-187) (-89) 4096) (.box (-185) (-91) 4096) (.box (-185) (-89) 4096)),by decide +kernel⟩

private theorem part1n94 : Verified (leaf row1 352000 547000 949850) (-47) (-23) 1024 :=
  branch (-47) (-23) 1024 part1n95 part1n96 part1n133 part1n134

private theorem part1n138 : Verified (leaf row1 352000 547000 949850) (-383) (-175) 8192 :=
  ⟨(.split (.box (-767) (-351) 16384) (.box (-767) (-349) 16384) (.split (.box (-1531) (-703) 32768) (.box (-1531) (-701) 32768) (.box (-1529) (-703) 32768) (.box (-1529) (-701) 32768)) (.box (-765) (-349) 16384)),by decide +kernel⟩

private theorem part1n139 : Verified (leaf row1 352000 547000 949850) (-383) (-173) 8192 :=
  ⟨(.box (-383) (-173) 8192),by decide +kernel⟩

private theorem part1n140 : Verified (leaf row1 352000 547000 949850) (-381) (-175) 8192 :=
  ⟨(.split (.split (.box (-1527) (-703) 32768) (.box (-1527) (-701) 32768) (.split (.box (-3051) (-1407) 65536) (.box (-3051) (-1405) 65536) (.box (-3049) (-1407) 65536) (.box (-3049) (-1405) 65536)) (.box (-1525) (-701) 32768)) (.box (-763) (-349) 16384) (.split (.box (-1523) (-703) 32768) (.box (-1523) (-701) 32768) (.box (-1521) (-703) 32768) (.box (-1521) (-701) 32768)) (.box (-761) (-349) 16384)),by decide +kernel⟩

private theorem part1n141 : Verified (leaf row1 352000 547000 949850) (-381) (-173) 8192 :=
  ⟨(.split (.box (-763) (-347) 16384) (.box (-763) (-345) 16384) (.box (-761) (-347) 16384) (.box (-761) (-345) 16384)),by decide +kernel⟩

private theorem part1n137 : Verified (leaf row1 352000 547000 949850) (-191) (-87) 4096 :=
  branch (-191) (-87) 4096 part1n138 part1n139 part1n140 part1n141

private theorem part1n142 : Verified (leaf row1 352000 547000 949850) (-191) (-85) 4096 :=
  ⟨(.split (.box (-383) (-171) 8192) (.box (-383) (-169) 8192) (.box (-381) (-171) 8192) (.box (-381) (-169) 8192)),by decide +kernel⟩

private theorem part1n143 : Verified (leaf row1 352000 547000 949850) (-189) (-87) 4096 :=
  ⟨(.split (.split (.box (-759) (-351) 16384) (.box (-759) (-349) 16384) (.box (-757) (-351) 16384) (.box (-757) (-349) 16384)) (.split (.box (-759) (-347) 16384) (.box (-759) (-345) 16384) (.box (-757) (-347) 16384) (.box (-757) (-345) 16384)) (.box (-377) (-175) 8192) (.box (-377) (-173) 8192)),by decide +kernel⟩

private theorem part1n144 : Verified (leaf row1 352000 547000 949850) (-189) (-85) 4096 :=
  ⟨(.split (.box (-379) (-171) 8192) (.box (-379) (-169) 8192) (.box (-377) (-171) 8192) (.box (-377) (-169) 8192)),by decide +kernel⟩

private theorem part1n136 : Verified (leaf row1 352000 547000 949850) (-95) (-43) 2048 :=
  branch (-95) (-43) 2048 part1n137 part1n142 part1n143 part1n144

private theorem part1n145 : Verified (leaf row1 352000 547000 949850) (-95) (-41) 2048 :=
  ⟨(.split (.box (-191) (-83) 4096) (.box (-191) (-81) 4096) (.box (-189) (-83) 4096) (.box (-189) (-81) 4096)),by decide +kernel⟩

private theorem part1n146 : Verified (leaf row1 352000 547000 949850) (-93) (-43) 2048 :=
  ⟨(.split (.box (-187) (-87) 4096) (.box (-187) (-85) 4096) (.box (-185) (-87) 4096) (.box (-185) (-85) 4096)),by decide +kernel⟩

private theorem part1n147 : Verified (leaf row1 352000 547000 949850) (-93) (-41) 2048 :=
  ⟨(.split (.box (-187) (-83) 4096) (.box (-187) (-81) 4096) (.box (-185) (-83) 4096) (.box (-185) (-81) 4096)),by decide +kernel⟩

private theorem part1n135 : Verified (leaf row1 352000 547000 949850) (-47) (-21) 1024 :=
  branch (-47) (-21) 1024 part1n136 part1n145 part1n146 part1n147

private theorem part1n148 : Verified (leaf row1 352000 547000 949850) (-45) (-23) 1024 :=
  ⟨(.split (.box (-91) (-47) 2048) (.box (-91) (-45) 2048) (.box (-89) (-47) 2048) (.box (-89) (-45) 2048)),by decide +kernel⟩

private theorem part1n149 : Verified (leaf row1 352000 547000 949850) (-45) (-21) 1024 :=
  ⟨(.split (.box (-91) (-43) 2048) (.box (-91) (-41) 2048) (.box (-89) (-43) 2048) (.box (-89) (-41) 2048)),by decide +kernel⟩

private theorem part1n93 : Verified (leaf row1 352000 547000 949850) (-23) (-11) 512 :=
  branch (-23) (-11) 512 part1n94 part1n135 part1n148 part1n149

private theorem part1n150 : Verified (leaf row1 352000 547000 949850) (-23) (-9) 512 :=
  ⟨(.split (.split (.box (-95) (-39) 2048) (.box (-95) (-37) 2048) (.box (-93) (-39) 2048) (.box (-93) (-37) 2048)) (.split (.box (-95) (-35) 2048) (.box (-95) (-33) 2048) (.box (-93) (-35) 2048) (.box (-93) (-33) 2048)) (.split (.box (-91) (-39) 2048) (.box (-91) (-37) 2048) (.box (-89) (-39) 2048) (.box (-89) (-37) 2048)) (.box (-45) (-17) 1024)),by decide +kernel⟩

private theorem part1n151 : Verified (leaf row1 352000 547000 949850) (-21) (-11) 512 :=
  ⟨(.split (.box (-43) (-23) 1024) (.box (-43) (-21) 1024) (.box (-41) (-23) 1024) (.box (-41) (-21) 1024)),by decide +kernel⟩

private theorem part1n152 : Verified (leaf row1 352000 547000 949850) (-21) (-9) 512 :=
  ⟨(.split (.box (-43) (-19) 1024) (.box (-43) (-17) 1024) (.box (-41) (-19) 1024) (.box (-41) (-17) 1024)),by decide +kernel⟩

private theorem part1n92 : Verified (leaf row1 352000 547000 949850) (-11) (-5) 256 :=
  branch (-11) (-5) 256 part1n93 part1n150 part1n151 part1n152

private theorem part1n153 : Verified (leaf row1 352000 547000 949850) (-9) (-7) 256 :=
  ⟨(.box (-9) (-7) 256),by decide +kernel⟩

private theorem part1n154 : Verified (leaf row1 352000 547000 949850) (-9) (-5) 256 :=
  ⟨(.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512)),by decide +kernel⟩

private theorem part1n90 : Verified (leaf row1 352000 547000 949850) (-5) (-3) 128 :=
  branch (-5) (-3) 128 part1n91 part1n92 part1n153 part1n154

private theorem part1n156 : Verified (leaf row1 352000 547000 949850) (-11) (-3) 256 :=
  ⟨(.split (.split (.box (-47) (-15) 1024) (.box (-47) (-13) 1024) (.box (-45) (-15) 1024) (.box (-45) (-13) 1024)) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.box (-21) (-7) 512) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.box (-41) (-11) 1024) (.box (-41) (-9) 1024))),by decide +kernel⟩

private theorem part1n157 : Verified (leaf row1 352000 547000 949850) (-11) (-1) 256 :=
  ⟨(.split (.box (-23) (-3) 512) (.box (-23) (-1) 512) (.box (-21) (-3) 512) (.box (-21) (-1) 512)),by decide +kernel⟩

private theorem part1n158 : Verified (leaf row1 352000 547000 949850) (-9) (-3) 256 :=
  ⟨(.split (.box (-19) (-7) 512) (.box (-19) (-5) 512) (.box (-17) (-7) 512) (.box (-17) (-5) 512)),by decide +kernel⟩

private theorem part1n159 : Verified (leaf row1 352000 547000 949850) (-9) (-1) 256 :=
  ⟨(.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512)),by decide +kernel⟩

private theorem part1n155 : Verified (leaf row1 352000 547000 949850) (-5) (-1) 128 :=
  branch (-5) (-1) 128 part1n156 part1n157 part1n158 part1n159

private theorem part1n63 : Verified (leaf row1 352000 547000 949850) (-3) (-1) 64 :=
  branch (-3) (-1) 64 part1n64 part1n85 part1n90 part1n155

private theorem part1n160 : Verified (leaf row1 352000 547000 949850) (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.box (-7) (-9) 256) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem part1n162 : Verified (leaf row1 352000 547000 949850) (-3) (-3) 128 :=
  ⟨(.split (.box (-7) (-7) 256) (.box (-7) (-5) 256) (.box (-5) (-7) 256) (.box (-5) (-5) 256)),by decide +kernel⟩

private theorem part1n164 : Verified (leaf row1 352000 547000 949850) (-7) (-3) 256 :=
  ⟨(.box (-7) (-3) 256),by decide +kernel⟩

private theorem part1n165 : Verified (leaf row1 352000 547000 949850) (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.box (-13) (-3) 512) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem part1n166 : Verified (leaf row1 352000 547000 949850) (-5) (-3) 256 :=
  ⟨(.split (.box (-11) (-7) 512) (.box (-11) (-5) 512) (.box (-9) (-7) 512) (.box (-9) (-5) 512)),by decide +kernel⟩

private theorem part1n167 : Verified (leaf row1 352000 547000 949850) (-5) (-1) 256 :=
  ⟨(.split (.box (-11) (-3) 512) (.box (-11) (-1) 512) (.box (-9) (-3) 512) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem part1n163 : Verified (leaf row1 352000 547000 949850) (-3) (-1) 128 :=
  branch (-3) (-1) 128 part1n164 part1n165 part1n166 part1n167

private theorem part1n168 : Verified (leaf row1 352000 547000 949850) (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.box (-7) (-9) 512) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem part1n170 : Verified (leaf row1 352000 547000 949850) (-3) (-3) 256 :=
  ⟨(.split (.box (-7) (-7) 512) (.box (-7) (-5) 512) (.box (-5) (-7) 512) (.box (-5) (-5) 512)),by decide +kernel⟩

private theorem part1n171 : Verified (leaf row1 352000 547000 949850) (-3) (-1) 256 :=
  ⟨(.split (.box (-7) (-3) 512) (.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem part1n172 : Verified (leaf row1 352000 547000 949850) (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem part1n174 : Verified (leaf row1 352000 547000 949850) (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem part1n175 : Verified (leaf row1 352000 547000 949850) (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.box (-9) (-5) 2048)) (.box (-5) (-1) 1024)),by decide +kernel⟩

private theorem part1n176 : Verified (leaf row1 352000 547000 949850) (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem part1n178 : Verified (leaf row1 352000 547000 949850) (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.box (-7) (-5) 2048) (.box (-5) (-7) 2048) (.box (-5) (-5) 2048)),by decide +kernel⟩

private theorem part1n180 : Verified (leaf row1 352000 547000 949850) (-7) (-3) 2048 :=
  ⟨(.box (-7) (-3) 2048),by decide +kernel⟩

private theorem part1n181 : Verified (leaf row1 352000 547000 949850) (-7) (-1) 2048 :=
  ⟨(.box (-7) (-1) 2048),by decide +kernel⟩

private theorem part1n182 : Verified (leaf row1 352000 547000 949850) (-5) (-3) 2048 :=
  ⟨(.split (.box (-11) (-7) 4096) (.box (-11) (-5) 4096) (.box (-9) (-7) 4096) (.box (-9) (-5) 4096)),by decide +kernel⟩

private theorem part1n183 : Verified (leaf row1 352000 547000 949850) (-5) (-1) 2048 :=
  ⟨(.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.split (.box (-19) (-7) 8192) (.box (-19) (-5) 8192) (.box (-17) (-7) 8192) (.box (-17) (-5) 8192)) (.split (.box (-19) (-3) 8192) (.box (-19) (-1) 8192) (.box (-17) (-3) 8192) (.box (-17) (-1) 8192))),by decide +kernel⟩

private theorem part1n179 : Verified (leaf row1 352000 547000 949850) (-3) (-1) 1024 :=
  branch (-3) (-1) 1024 part1n180 part1n181 part1n182 part1n183

private theorem part1n184 : Verified (leaf row1 352000 547000 949850) (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.split (.box (-7) (-11) 4096) (.box (-7) (-9) 4096) (.box (-5) (-11) 4096) (.box (-5) (-9) 4096)) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem part1n186 : Verified (leaf row1 352000 547000 949850) (-3) (-3) 2048 :=
  ⟨(.split (.box (-7) (-7) 4096) (.split (.box (-15) (-11) 8192) (.box (-15) (-9) 8192) (.box (-13) (-11) 8192) (.box (-13) (-9) 8192)) (.box (-5) (-7) 4096) (.split (.box (-11) (-11) 8192) (.box (-11) (-9) 8192) (.box (-9) (-11) 8192) (.box (-9) (-9) 8192))),by decide +kernel⟩

private theorem part1n188 : Verified (leaf row1 352000 547000 949850) (-7) (-3) 4096 :=
  ⟨(.split (.box (-15) (-7) 8192) (.box (-15) (-5) 8192) (.split (.box (-27) (-15) 16384) (.box (-27) (-13) 16384) (.box (-25) (-15) 16384) (.box (-25) (-13) 16384)) (.split (.box (-27) (-11) 16384) (.box (-27) (-9) 16384) (.box (-25) (-11) 16384) (.box (-25) (-9) 16384))),by decide +kernel⟩

private theorem part1n189 : Verified (leaf row1 352000 547000 949850) (-7) (-1) 4096 :=
  ⟨(.split (.box (-15) (-3) 8192) (.box (-15) (-1) 8192) (.split (.box (-27) (-7) 16384) (.box (-27) (-5) 16384) (.box (-25) (-7) 16384) (.split (.box (-51) (-11) 32768) (.box (-51) (-9) 32768) (.box (-49) (-11) 32768) (.box (-49) (-9) 32768))) (.split (.box (-27) (-3) 16384) (.box (-27) (-1) 16384) (.box (-25) (-3) 16384) (.box (-25) (-1) 16384))),by decide +kernel⟩

private theorem part1n190 : Verified (leaf row1 352000 547000 949850) (-5) (-3) 4096 :=
  ⟨(.split (.box (-11) (-7) 8192) (.split (.box (-23) (-11) 16384) (.box (-23) (-9) 16384) (.box (-21) (-11) 16384) (.box (-21) (-9) 16384)) (.box (-9) (-7) 8192) (.box (-9) (-5) 8192)),by decide +kernel⟩

private theorem part1n193 : Verified (leaf row1 352000 547000 949850) (-23) (-7) 16384 :=
  ⟨(.split (.box (-47) (-15) 32768) (.box (-47) (-13) 32768) (.box (-45) (-15) 32768) (.box (-45) (-13) 32768)),by decide +kernel⟩

private theorem part1n194 : Verified (leaf row1 352000 547000 949850) (-23) (-5) 16384 :=
  ⟨(.split (.box (-47) (-11) 32768) (.box (-47) (-9) 32768) (.box (-45) (-11) 32768) (.box (-45) (-9) 32768)),by decide +kernel⟩

private theorem part1n195 : Verified (leaf row1 352000 547000 949850) (-21) (-7) 16384 :=
  ⟨(.split (.box (-43) (-15) 32768) (.box (-43) (-13) 32768) (.box (-41) (-15) 32768) (.box (-41) (-13) 32768)),by decide +kernel⟩

private theorem part1n196 : Verified (leaf row1 352000 547000 949850) (-21) (-5) 16384 :=
  ⟨(.split (.box (-43) (-11) 32768) (.split (.box (-87) (-19) 65536) (.box (-87) (-17) 65536) (.box (-85) (-19) 65536) (.box (-85) (-17) 65536)) (.box (-41) (-11) 32768) (.box (-41) (-9) 32768)),by decide +kernel⟩

private theorem part1n192 : Verified (leaf row1 352000 547000 949850) (-11) (-3) 8192 :=
  branch (-11) (-3) 8192 part1n193 part1n194 part1n195 part1n196

private theorem part1n198 : Verified (leaf row1 352000 547000 949850) (-23) (-3) 16384 :=
  ⟨(.split (.box (-47) (-7) 32768) (.box (-47) (-5) 32768) (.split (.box (-91) (-15) 65536) (.box (-91) (-13) 65536) (.box (-89) (-15) 65536) (.box (-89) (-13) 65536)) (.split (.box (-91) (-11) 65536) (.box (-91) (-9) 65536) (.box (-89) (-11) 65536) (.box (-89) (-9) 65536))),by decide +kernel⟩

private theorem part1n199 : Verified (leaf row1 352000 547000 949850) (-23) (-1) 16384 :=
  ⟨(.split (.box (-47) (-3) 32768) (.box (-47) (-1) 32768) (.box (-45) (-3) 32768) (.box (-45) (-1) 32768)),by decide +kernel⟩

private theorem part1n201 : Verified (leaf row1 352000 547000 949850) (-43) (-7) 32768 :=
  ⟨(.split (.box (-87) (-15) 65536) (.box (-87) (-13) 65536) (.box (-85) (-15) 65536) (.box (-85) (-13) 65536)),by decide +kernel⟩

private theorem part1n202 : Verified (leaf row1 352000 547000 949850) (-43) (-5) 32768 :=
  ⟨(.split (.box (-87) (-11) 65536) (.box (-87) (-9) 65536) (.box (-85) (-11) 65536) (.box (-85) (-9) 65536)),by decide +kernel⟩

private theorem part1n203 : Verified (leaf row1 352000 547000 949850) (-41) (-7) 32768 :=
  ⟨(.split (.box (-83) (-15) 65536) (.box (-83) (-13) 65536) (.box (-81) (-15) 65536) (.box (-81) (-13) 65536)),by decide +kernel⟩

private theorem part1n204 : Verified (leaf row1 352000 547000 949850) (-41) (-5) 32768 :=
  ⟨(.split (.box (-83) (-11) 65536) (.box (-83) (-9) 65536) (.box (-81) (-11) 65536) (.box (-81) (-9) 65536)),by decide +kernel⟩

private theorem part1n200 : Verified (leaf row1 352000 547000 949850) (-21) (-3) 16384 :=
  branch (-21) (-3) 16384 part1n201 part1n202 part1n203 part1n204

private theorem part1n206 : Verified (leaf row1 352000 547000 949850) (-43) (-3) 32768 :=
  ⟨(.split (.box (-87) (-7) 65536) (.box (-87) (-5) 65536) (.box (-85) (-7) 65536) (.box (-85) (-5) 65536)),by decide +kernel⟩

private theorem part1n207 : Verified (leaf row1 352000 547000 949850) (-43) (-1) 32768 :=
  ⟨(.split (.box (-87) (-3) 65536) (.box (-87) (-1) 65536) (.box (-85) (-3) 65536) (.box (-85) (-1) 65536)),by decide +kernel⟩

private theorem part1n208 : Verified (leaf row1 352000 547000 949850) (-41) (-3) 32768 :=
  ⟨(.split (.box (-83) (-7) 65536) (.box (-83) (-5) 65536) (.box (-81) (-7) 65536) (.box (-81) (-5) 65536)),by decide +kernel⟩

private theorem part1n209 : Verified (leaf row1 352000 547000 949850) (-41) (-1) 32768 :=
  ⟨(.split (.box (-83) (-3) 65536) (.box (-83) (-1) 65536) (.box (-81) (-3) 65536) (.box (-81) (-1) 65536)),by decide +kernel⟩

private theorem part1n205 : Verified (leaf row1 352000 547000 949850) (-21) (-1) 16384 :=
  branch (-21) (-1) 16384 part1n206 part1n207 part1n208 part1n209

private theorem part1n197 : Verified (leaf row1 352000 547000 949850) (-11) (-1) 8192 :=
  branch (-11) (-1) 8192 part1n198 part1n199 part1n200 part1n205

private theorem part1n210 : Verified (leaf row1 352000 547000 949850) (-9) (-3) 8192 :=
  ⟨(.split (.box (-19) (-7) 16384) (.split (.box (-39) (-11) 32768) (.box (-39) (-9) 32768) (.box (-37) (-11) 32768) (.box (-37) (-9) 32768)) (.box (-17) (-7) 16384) (.box (-17) (-5) 16384)),by decide +kernel⟩

private theorem part1n212 : Verified (leaf row1 352000 547000 949850) (-19) (-3) 16384 :=
  ⟨(.split (.box (-39) (-7) 32768) (.split (.box (-79) (-11) 65536) (.box (-79) (-9) 65536) (.box (-77) (-11) 65536) (.box (-77) (-9) 65536)) (.box (-37) (-7) 32768) (.box (-37) (-5) 32768)),by decide +kernel⟩

private theorem part1n213 : Verified (leaf row1 352000 547000 949850) (-19) (-1) 16384 :=
  ⟨(.split (.split (.box (-79) (-7) 65536) (.box (-79) (-5) 65536) (.box (-77) (-7) 65536) (.box (-77) (-5) 65536)) (.split (.box (-79) (-3) 65536) (.box (-79) (-1) 65536) (.box (-77) (-3) 65536) (.box (-77) (-1) 65536)) (.box (-37) (-3) 32768) (.split (.box (-75) (-3) 65536) (.box (-75) (-1) 65536) (.box (-73) (-3) 65536) (.box (-73) (-1) 65536))),by decide +kernel⟩

private theorem part1n214 : Verified (leaf row1 352000 547000 949850) (-17) (-3) 16384 :=
  ⟨(.box (-17) (-3) 16384),by decide +kernel⟩

private theorem part1n215 : Verified (leaf row1 352000 547000 949850) (-17) (-1) 16384 :=
  ⟨(.split (.box (-35) (-3) 32768) (.box (-35) (-1) 32768) (.box (-33) (-3) 32768) (.box (-33) (-1) 32768)),by decide +kernel⟩

private theorem part1n211 : Verified (leaf row1 352000 547000 949850) (-9) (-1) 8192 :=
  branch (-9) (-1) 8192 part1n212 part1n213 part1n214 part1n215

private theorem part1n191 : Verified (leaf row1 352000 547000 949850) (-5) (-1) 4096 :=
  branch (-5) (-1) 4096 part1n192 part1n197 part1n210 part1n211

private theorem part1n187 : Verified (leaf row1 352000 547000 949850) (-3) (-1) 2048 :=
  branch (-3) (-1) 2048 part1n188 part1n189 part1n190 part1n191

private theorem part1n216 : Verified (leaf row1 352000 547000 949850) (-1) (-3) 2048 :=
  ⟨(.split (.box (-3) (-7) 4096) (.box (-3) (-5) 4096) (.box (-1) (-7) 4096) (.box (-1) (-5) 4096)),by decide +kernel⟩

private theorem part1n217 : Verified (leaf row1 352000 547000 949850) (-1) (-1) 2048 :=
  ⟨(.split (.split (.box (-7) (-7) 8192) (.box (-7) (-5) 8192) (.box (-5) (-7) 8192) (.box (-5) (-5) 8192)) (.split (.box (-7) (-3) 8192) (.split (.box (-15) (-3) 16384) (.box (-15) (-1) 16384) (.box (-13) (-3) 16384) (.box (-13) (-1) 16384)) (.box (-5) (-3) 8192) (.box (-5) (-1) 8192)) (.box (-1) (-3) 4096) (.box (-1) (-1) 4096)),by decide +kernel⟩

private theorem part1n185 : Verified (leaf row1 352000 547000 949850) (-1) (-1) 1024 :=
  branch (-1) (-1) 1024 part1n186 part1n187 part1n216 part1n217

private theorem part1n177 : Verified (leaf row1 352000 547000 949850) (-1) (-1) 512 :=
  branch (-1) (-1) 512 part1n178 part1n179 part1n184 part1n185

private theorem part1n173 : Verified (leaf row1 352000 547000 949850) (-1) (-1) 256 :=
  branch (-1) (-1) 256 part1n174 part1n175 part1n176 part1n177

private theorem part1n169 : Verified (leaf row1 352000 547000 949850) (-1) (-1) 128 :=
  branch (-1) (-1) 128 part1n170 part1n171 part1n172 part1n173

private theorem part1n161 : Verified (leaf row1 352000 547000 949850) (-1) (-1) 64 :=
  branch (-1) (-1) 64 part1n162 part1n163 part1n168 part1n169

private theorem part1n53 : Verified (leaf row1 352000 547000 949850) (-1) (-1) 32 :=
  branch (-1) (-1) 32 part1n54 part1n63 part1n160 part1n161

private theorem part1n33 : Verified (leaf row1 352000 547000 949850) (-1) (-1) 16 :=
  branch (-1) (-1) 16 part1n34 part1n39 part1n52 part1n53

private theorem part1n13 : Verified (leaf row1 352000 547000 949850) (-1) (-1) 8 :=
  branch (-1) (-1) 8 part1n14 part1n19 part1n32 part1n33

private theorem part1n5 : Verified (leaf row1 352000 547000 949850) (-1) (-1) 4 :=
  branch (-1) (-1) 4 part1n6 part1n7 part1n12 part1n13

private theorem part1n1 : Verified (leaf row1 352000 547000 949850) (-1) (-1) 2 :=
  branch (-1) (-1) 2 part1n2 part1n3 part1n4 part1n5

private theorem part1n219 : Verified (leaf row1 352000 547000 949850) (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem part1n220 : Verified (leaf row1 352000 547000 949850) (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem part1n223 : Verified (leaf row1 352000 547000 949850) (-7) 1 16 :=
  ⟨(.box (-7) 1 16),by decide +kernel⟩

private theorem part1n224 : Verified (leaf row1 352000 547000 949850) (-7) 3 16 :=
  ⟨(.box (-7) 3 16),by decide +kernel⟩

private theorem part1n225 : Verified (leaf row1 352000 547000 949850) (-5) 1 16 :=
  ⟨(.split (.split (.box (-23) 1 64) (.box (-23) 3 64) (.box (-21) 1 64) (.box (-21) 3 64)) (.box (-11) 3 32) (.split (.box (-19) 1 64) (.box (-19) 3 64) (.box (-17) 1 64) (.box (-17) 3 64)) (.split (.box (-19) 5 64) (.box (-19) 7 64) (.box (-17) 5 64) (.box (-17) 7 64))),by decide +kernel⟩

private theorem part1n226 : Verified (leaf row1 352000 547000 949850) (-5) 3 16 :=
  ⟨(.box (-5) 3 16),by decide +kernel⟩

private theorem part1n222 : Verified (leaf row1 352000 547000 949850) (-3) 1 8 :=
  branch (-3) 1 8 part1n223 part1n224 part1n225 part1n226

private theorem part1n227 : Verified (leaf row1 352000 547000 949850) (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem part1n230 : Verified (leaf row1 352000 547000 949850) (-7) 1 32 :=
  ⟨(.split (.box (-15) 1 64) (.box (-15) 3 64) (.split (.box (-27) 1 128) (.box (-27) 3 128) (.box (-25) 1 128) (.box (-25) 3 128)) (.box (-13) 3 64)),by decide +kernel⟩

private theorem part1n231 : Verified (leaf row1 352000 547000 949850) (-7) 3 32 :=
  ⟨(.split (.box (-15) 5 64) (.box (-15) 7 64) (.box (-13) 5 64) (.box (-13) 7 64)),by decide +kernel⟩

private theorem part1n232 : Verified (leaf row1 352000 547000 949850) (-5) 1 32 :=
  ⟨(.split (.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)) (.box (-11) 3 64) (.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)) (.split (.box (-19) 5 128) (.box (-19) 7 128) (.box (-17) 5 128) (.box (-17) 7 128))),by decide +kernel⟩

private theorem part1n233 : Verified (leaf row1 352000 547000 949850) (-5) 3 32 :=
  ⟨(.split (.box (-11) 5 64) (.box (-11) 7 64) (.split (.box (-19) 9 128) (.box (-19) 11 128) (.box (-17) 9 128) (.box (-17) 11 128)) (.split (.box (-19) 13 128) (.box (-19) 15 128) (.box (-17) 13 128) (.box (-17) 15 128))),by decide +kernel⟩

private theorem part1n229 : Verified (leaf row1 352000 547000 949850) (-3) 1 16 :=
  branch (-3) 1 16 part1n230 part1n231 part1n232 part1n233

private theorem part1n234 : Verified (leaf row1 352000 547000 949850) (-3) 3 16 :=
  ⟨(.split (.split (.box (-15) 9 64) (.box (-15) 11 64) (.box (-13) 9 64) (.box (-13) 11 64)) (.box (-7) 7 32) (.split (.box (-11) 9 64) (.box (-11) 11 64) (.box (-9) 9 64) (.box (-9) 11 64)) (.split (.box (-11) 13 64) (.box (-11) 15 64) (.box (-9) 13 64) (.box (-9) 15 64))),by decide +kernel⟩

private theorem part1n237 : Verified (leaf row1 352000 547000 949850) (-7) 1 64 :=
  ⟨(.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)),by decide +kernel⟩

private theorem part1n238 : Verified (leaf row1 352000 547000 949850) (-7) 3 64 :=
  ⟨(.split (.box (-15) 5 128) (.box (-15) 7 128) (.box (-13) 5 128) (.box (-13) 7 128)),by decide +kernel⟩

private theorem part1n239 : Verified (leaf row1 352000 547000 949850) (-5) 1 64 :=
  ⟨(.split (.split (.box (-23) 1 256) (.box (-23) 3 256) (.box (-21) 1 256) (.box (-21) 3 256)) (.box (-11) 3 128) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))),by decide +kernel⟩

private theorem part1n240 : Verified (leaf row1 352000 547000 949850) (-5) 3 64 :=
  ⟨(.split (.box (-11) 5 128) (.box (-11) 7 128) (.split (.box (-19) 9 256) (.box (-19) 11 256) (.box (-17) 9 256) (.box (-17) 11 256)) (.split (.box (-19) 13 256) (.box (-19) 15 256) (.box (-17) 13 256) (.box (-17) 15 256))),by decide +kernel⟩

private theorem part1n236 : Verified (leaf row1 352000 547000 949850) (-3) 1 32 :=
  branch (-3) 1 32 part1n237 part1n238 part1n239 part1n240

private theorem part1n242 : Verified (leaf row1 352000 547000 949850) (-7) 5 64 :=
  ⟨(.split (.box (-15) 9 128) (.box (-15) 11 128) (.box (-13) 9 128) (.box (-13) 11 128)),by decide +kernel⟩

private theorem part1n243 : Verified (leaf row1 352000 547000 949850) (-7) 7 64 :=
  ⟨(.split (.box (-15) 13 128) (.box (-15) 15 128) (.box (-13) 13 128) (.box (-13) 15 128)),by decide +kernel⟩

private theorem part1n244 : Verified (leaf row1 352000 547000 949850) (-5) 5 64 :=
  ⟨(.split (.box (-11) 9 128) (.box (-11) 11 128) (.box (-9) 9 128) (.box (-9) 11 128)),by decide +kernel⟩

private theorem part1n245 : Verified (leaf row1 352000 547000 949850) (-5) 7 64 :=
  ⟨(.split (.box (-11) 13 128) (.box (-11) 15 128) (.box (-9) 13 128) (.box (-9) 15 128)),by decide +kernel⟩

private theorem part1n241 : Verified (leaf row1 352000 547000 949850) (-3) 3 32 :=
  branch (-3) 3 32 part1n242 part1n243 part1n244 part1n245

private theorem part1n248 : Verified (leaf row1 352000 547000 949850) (-7) 1 128 :=
  ⟨(.split (.box (-15) 1 256) (.box (-15) 3 256) (.split (.box (-27) 1 512) (.box (-27) 3 512) (.box (-25) 1 512) (.box (-25) 3 512)) (.box (-13) 3 256)),by decide +kernel⟩

private theorem part1n249 : Verified (leaf row1 352000 547000 949850) (-7) 3 128 :=
  ⟨(.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)),by decide +kernel⟩

private theorem part1n251 : Verified (leaf row1 352000 547000 949850) (-11) 1 256 :=
  ⟨(.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)),by decide +kernel⟩

private theorem part1n252 : Verified (leaf row1 352000 547000 949850) (-11) 3 256 :=
  ⟨(.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)),by decide +kernel⟩

private theorem part1n253 : Verified (leaf row1 352000 547000 949850) (-9) 1 256 :=
  ⟨(.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.box (-17) 3 512)),by decide +kernel⟩

private theorem part1n254 : Verified (leaf row1 352000 547000 949850) (-9) 3 256 :=
  ⟨(.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512)),by decide +kernel⟩

private theorem part1n250 : Verified (leaf row1 352000 547000 949850) (-5) 1 128 :=
  branch (-5) 1 128 part1n251 part1n252 part1n253 part1n254

private theorem part1n255 : Verified (leaf row1 352000 547000 949850) (-5) 3 128 :=
  ⟨(.split (.split (.box (-23) 9 512) (.box (-23) 11 512) (.box (-21) 9 512) (.box (-21) 11 512)) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.split (.box (-19) 13 512) (.box (-19) 15 512) (.box (-17) 13 512) (.box (-17) 15 512))),by decide +kernel⟩

private theorem part1n247 : Verified (leaf row1 352000 547000 949850) (-3) 1 64 :=
  branch (-3) 1 64 part1n248 part1n249 part1n250 part1n255

private theorem part1n257 : Verified (leaf row1 352000 547000 949850) (-7) 5 128 :=
  ⟨(.split (.box (-15) 9 256) (.box (-15) 11 256) (.box (-13) 9 256) (.box (-13) 11 256)),by decide +kernel⟩

private theorem part1n258 : Verified (leaf row1 352000 547000 949850) (-7) 7 128 :=
  ⟨(.split (.box (-15) 13 256) (.box (-15) 15 256) (.box (-13) 13 256) (.box (-13) 15 256)),by decide +kernel⟩

private theorem part1n259 : Verified (leaf row1 352000 547000 949850) (-5) 5 128 :=
  ⟨(.split (.box (-11) 9 256) (.box (-11) 11 256) (.box (-9) 9 256) (.box (-9) 11 256)),by decide +kernel⟩

private theorem part1n260 : Verified (leaf row1 352000 547000 949850) (-5) 7 128 :=
  ⟨(.split (.box (-11) 13 256) (.box (-11) 15 256) (.box (-9) 13 256) (.box (-9) 15 256)),by decide +kernel⟩

private theorem part1n256 : Verified (leaf row1 352000 547000 949850) (-3) 3 64 :=
  branch (-3) 3 64 part1n257 part1n258 part1n259 part1n260

private theorem part1n263 : Verified (leaf row1 352000 547000 949850) (-7) 1 256 :=
  ⟨(.split (.box (-15) 1 512) (.box (-15) 3 512) (.split (.box (-27) 1 1024) (.box (-27) 3 1024) (.box (-25) 1 1024) (.box (-25) 3 1024)) (.split (.box (-27) 5 1024) (.box (-27) 7 1024) (.box (-25) 5 1024) (.box (-25) 7 1024))),by decide +kernel⟩

private theorem part1n264 : Verified (leaf row1 352000 547000 949850) (-7) 3 256 :=
  ⟨(.split (.box (-15) 5 512) (.box (-15) 7 512) (.split (.box (-27) 9 1024) (.box (-27) 11 1024) (.box (-25) 9 1024) (.box (-25) 11 1024)) (.box (-13) 7 512)),by decide +kernel⟩

private theorem part1n266 : Verified (leaf row1 352000 547000 949850) (-11) 1 512 :=
  ⟨(.split (.box (-23) 1 1024) (.box (-23) 3 1024) (.box (-21) 1 1024) (.split (.box (-43) 5 2048) (.box (-43) 7 2048) (.box (-41) 5 2048) (.box (-41) 7 2048))),by decide +kernel⟩

private theorem part1n267 : Verified (leaf row1 352000 547000 949850) (-11) 3 512 :=
  ⟨(.split (.box (-23) 5 1024) (.box (-23) 7 1024) (.split (.box (-43) 9 2048) (.box (-43) 11 2048) (.box (-41) 9 2048) (.box (-41) 11 2048)) (.split (.box (-43) 13 2048) (.box (-43) 15 2048) (.box (-41) 13 2048) (.box (-41) 15 2048))),by decide +kernel⟩

private theorem part1n269 : Verified (leaf row1 352000 547000 949850) (-19) 1 1024 :=
  ⟨(.box (-19) 1 1024),by decide +kernel⟩

private theorem part1n270 : Verified (leaf row1 352000 547000 949850) (-19) 3 1024 :=
  ⟨(.split (.box (-39) 5 2048) (.box (-39) 7 2048) (.box (-37) 5 2048) (.split (.box (-75) 13 4096) (.box (-75) 15 4096) (.box (-73) 13 4096) (.split (.box (-147) 29 8192) (.box (-147) 31 8192) (.box (-145) 29 8192) (.box (-145) 31 8192)))),by decide +kernel⟩

private theorem part1n271 : Verified (leaf row1 352000 547000 949850) (-17) 1 1024 :=
  ⟨(.split (.box (-35) 1 2048) (.box (-35) 3 2048) (.box (-33) 1 2048) (.box (-33) 3 2048)),by decide +kernel⟩

private theorem part1n273 : Verified (leaf row1 352000 547000 949850) (-35) 5 2048 :=
  ⟨(.box (-35) 5 2048),by decide +kernel⟩

private theorem part1n275 : Verified (leaf row1 352000 547000 949850) (-71) 13 4096 :=
  ⟨(.box (-71) 13 4096),by decide +kernel⟩

private theorem part1n276 : Verified (leaf row1 352000 547000 949850) (-71) 15 4096 :=
  ⟨(.split (.box (-143) 29 8192) (.box (-143) 31 8192) (.box (-141) 29 8192) (.split (.box (-283) 61 16384) (.box (-283) 63 16384) (.box (-281) 61 16384) (.box (-281) 63 16384))),by decide +kernel⟩

private theorem part1n277 : Verified (leaf row1 352000 547000 949850) (-69) 13 4096 :=
  ⟨(.box (-69) 13 4096),by decide +kernel⟩

private theorem part1n279 : Verified (leaf row1 352000 547000 949850) (-139) 29 8192 :=
  ⟨(.box (-139) 29 8192),by decide +kernel⟩

private theorem part1n280 : Verified (leaf row1 352000 547000 949850) (-139) 31 8192 :=
  ⟨(.split (.box (-279) 61 16384) (.split (.box (-559) 125 32768) (.box (-559) 127 32768) (.box (-557) 125 32768) (.box (-557) 127 32768)) (.box (-277) 61 16384) (.split (.box (-555) 125 32768) (.box (-555) 127 32768) (.box (-553) 125 32768) (.box (-553) 127 32768))),by decide +kernel⟩

private theorem part1n281 : Verified (leaf row1 352000 547000 949850) (-137) 29 8192 :=
  ⟨(.box (-137) 29 8192),by decide +kernel⟩

private theorem part1n282 : Verified (leaf row1 352000 547000 949850) (-137) 31 8192 :=
  ⟨(.split (.box (-275) 61 16384) (.split (.box (-551) 125 32768) (.box (-551) 127 32768) (.box (-549) 125 32768) (.box (-549) 127 32768)) (.box (-273) 61 16384) (.box (-273) 63 16384)),by decide +kernel⟩

private theorem part1n278 : Verified (leaf row1 352000 547000 949850) (-69) 15 4096 :=
  branch (-69) 15 4096 part1n279 part1n280 part1n281 part1n282

private theorem part1n274 : Verified (leaf row1 352000 547000 949850) (-35) 7 2048 :=
  branch (-35) 7 2048 part1n275 part1n276 part1n277 part1n278

private theorem part1n283 : Verified (leaf row1 352000 547000 949850) (-33) 5 2048 :=
  ⟨(.box (-33) 5 2048),by decide +kernel⟩

private theorem part1n284 : Verified (leaf row1 352000 547000 949850) (-33) 7 2048 :=
  ⟨(.split (.box (-67) 13 4096) (.split (.box (-135) 29 8192) (.box (-135) 31 8192) (.box (-133) 29 8192) (.box (-133) 31 8192)) (.box (-65) 13 4096) (.box (-65) 15 4096)),by decide +kernel⟩

private theorem part1n272 : Verified (leaf row1 352000 547000 949850) (-17) 3 1024 :=
  branch (-17) 3 1024 part1n273 part1n274 part1n283 part1n284

private theorem part1n268 : Verified (leaf row1 352000 547000 949850) (-9) 1 512 :=
  branch (-9) 1 512 part1n269 part1n270 part1n271 part1n272

private theorem part1n286 : Verified (leaf row1 352000 547000 949850) (-19) 5 1024 :=
  ⟨(.split (.box (-39) 9 2048) (.box (-39) 11 2048) (.split (.box (-75) 17 4096) (.box (-75) 19 4096) (.split (.box (-147) 33 8192) (.box (-147) 35 8192) (.box (-145) 33 8192) (.box (-145) 35 8192)) (.box (-73) 19 4096)) (.split (.box (-75) 21 4096) (.box (-75) 23 4096) (.box (-73) 21 4096) (.box (-73) 23 4096))),by decide +kernel⟩

private theorem part1n287 : Verified (leaf row1 352000 547000 949850) (-19) 7 1024 :=
  ⟨(.split (.box (-39) 13 2048) (.box (-39) 15 2048) (.box (-37) 13 2048) (.box (-37) 15 2048)),by decide +kernel⟩

private theorem part1n291 : Verified (leaf row1 352000 547000 949850) (-143) 33 8192 :=
  ⟨(.box (-143) 33 8192),by decide +kernel⟩

private theorem part1n292 : Verified (leaf row1 352000 547000 949850) (-143) 35 8192 :=
  ⟨(.box (-143) 35 8192),by decide +kernel⟩

private theorem part1n293 : Verified (leaf row1 352000 547000 949850) (-141) 33 8192 :=
  ⟨(.split (.box (-283) 65 16384) (.box (-283) 67 16384) (.split (.box (-563) 129 32768) (.box (-563) 131 32768) (.box (-561) 129 32768) (.box (-561) 131 32768)) (.split (.box (-563) 133 32768) (.box (-563) 135 32768) (.box (-561) 133 32768) (.box (-561) 135 32768))),by decide +kernel⟩

private theorem part1n294 : Verified (leaf row1 352000 547000 949850) (-141) 35 8192 :=
  ⟨(.split (.box (-283) 69 16384) (.box (-283) 71 16384) (.box (-281) 69 16384) (.box (-281) 71 16384)),by decide +kernel⟩

private theorem part1n290 : Verified (leaf row1 352000 547000 949850) (-71) 17 4096 :=
  branch (-71) 17 4096 part1n291 part1n292 part1n293 part1n294

private theorem part1n295 : Verified (leaf row1 352000 547000 949850) (-71) 19 4096 :=
  ⟨(.split (.box (-143) 37 8192) (.box (-143) 39 8192) (.box (-141) 37 8192) (.box (-141) 39 8192)),by decide +kernel⟩

private theorem part1n299 : Verified (leaf row1 352000 547000 949850) (-559) 129 32768 :=
  ⟨(.split (.box (-1119) 257 65536) (.box (-1119) 259 65536) (.box (-1117) 257 65536) (.box (-1117) 259 65536)),by decide +kernel⟩

private theorem part1n300 : Verified (leaf row1 352000 547000 949850) (-559) 131 32768 :=
  ⟨(.split (.box (-1119) 261 65536) (.box (-1119) 263 65536) (.box (-1117) 261 65536) (.box (-1117) 263 65536)),by decide +kernel⟩

private theorem part1n301 : Verified (leaf row1 352000 547000 949850) (-557) 129 32768 :=
  ⟨(.split (.box (-1115) 257 65536) (.box (-1115) 259 65536) (.box (-1113) 257 65536) (.split (.box (-2227) 517 131072) (.box (-2227) 519 131072) (.box (-2225) 517 131072) (.box (-2225) 519 131072))),by decide +kernel⟩

private theorem part1n302 : Verified (leaf row1 352000 547000 949850) (-557) 131 32768 :=
  ⟨(.split (.box (-1115) 261 65536) (.box (-1115) 263 65536) (.split (.box (-2227) 521 131072) (.box (-2227) 523 131072) (.box (-2225) 521 131072) (.box (-2225) 523 131072)) (.split (.box (-2227) 525 131072) (.box (-2227) 527 131072) (.box (-2225) 525 131072) (.box (-2225) 527 131072))),by decide +kernel⟩

private theorem part1n298 : Verified (leaf row1 352000 547000 949850) (-279) 65 16384 :=
  branch (-279) 65 16384 part1n299 part1n300 part1n301 part1n302

private theorem part1n303 : Verified (leaf row1 352000 547000 949850) (-279) 67 16384 :=
  ⟨(.split (.box (-559) 133 32768) (.box (-559) 135 32768) (.split (.box (-1115) 265 65536) (.box (-1115) 267 65536) (.box (-1113) 265 65536) (.box (-1113) 267 65536)) (.box (-557) 135 32768)),by decide +kernel⟩

private theorem part1n305 : Verified (leaf row1 352000 547000 949850) (-555) 129 32768 :=
  ⟨(.split (.box (-1111) 257 65536) (.split (.box (-2223) 517 131072) (.box (-2223) 519 131072) (.box (-2221) 517 131072) (.box (-2221) 519 131072)) (.box (-1109) 257 65536) (.split (.box (-2219) 517 131072) (.box (-2219) 519 131072) (.box (-2217) 517 131072) (.box (-2217) 519 131072))),by decide +kernel⟩

private theorem part1n306 : Verified (leaf row1 352000 547000 949850) (-555) 131 32768 :=
  ⟨(.split (.split (.box (-2223) 521 131072) (.box (-2223) 523 131072) (.box (-2221) 521 131072) (.box (-2221) 523 131072)) (.split (.box (-2223) 525 131072) (.box (-2223) 527 131072) (.box (-2221) 525 131072) (.box (-2221) 527 131072)) (.split (.box (-2219) 521 131072) (.box (-2219) 523 131072) (.box (-2217) 521 131072) (.box (-2217) 523 131072)) (.box (-1109) 263 65536)),by decide +kernel⟩

private theorem part1n307 : Verified (leaf row1 352000 547000 949850) (-553) 129 32768 :=
  ⟨(.split (.box (-1107) 257 65536) (.box (-1107) 259 65536) (.box (-1105) 257 65536) (.box (-1105) 259 65536)),by decide +kernel⟩

private theorem part1n308 : Verified (leaf row1 352000 547000 949850) (-553) 131 32768 :=
  ⟨(.split (.box (-1107) 261 65536) (.box (-1107) 263 65536) (.box (-1105) 261 65536) (.box (-1105) 263 65536)),by decide +kernel⟩

private theorem part1n304 : Verified (leaf row1 352000 547000 949850) (-277) 65 16384 :=
  branch (-277) 65 16384 part1n305 part1n306 part1n307 part1n308

private theorem part1n309 : Verified (leaf row1 352000 547000 949850) (-277) 67 16384 :=
  ⟨(.split (.split (.box (-1111) 265 65536) (.box (-1111) 267 65536) (.box (-1109) 265 65536) (.box (-1109) 267 65536)) (.box (-555) 135 32768) (.box (-553) 133 32768) (.box (-553) 135 32768)),by decide +kernel⟩

private theorem part1n297 : Verified (leaf row1 352000 547000 949850) (-139) 33 8192 :=
  branch (-139) 33 8192 part1n298 part1n303 part1n304 part1n309

private theorem part1n310 : Verified (leaf row1 352000 547000 949850) (-139) 35 8192 :=
  ⟨(.split (.box (-279) 69 16384) (.box (-279) 71 16384) (.box (-277) 69 16384) (.box (-277) 71 16384)),by decide +kernel⟩

private theorem part1n311 : Verified (leaf row1 352000 547000 949850) (-137) 33 8192 :=
  ⟨(.split (.split (.box (-551) 129 32768) (.box (-551) 131 32768) (.box (-549) 129 32768) (.box (-549) 131 32768)) (.split (.box (-551) 133 32768) (.box (-551) 135 32768) (.box (-549) 133 32768) (.box (-549) 135 32768)) (.box (-273) 65 16384) (.box (-273) 67 16384)),by decide +kernel⟩

private theorem part1n312 : Verified (leaf row1 352000 547000 949850) (-137) 35 8192 :=
  ⟨(.split (.box (-275) 69 16384) (.box (-275) 71 16384) (.box (-273) 69 16384) (.box (-273) 71 16384)),by decide +kernel⟩

private theorem part1n296 : Verified (leaf row1 352000 547000 949850) (-69) 17 4096 :=
  branch (-69) 17 4096 part1n297 part1n310 part1n311 part1n312

private theorem part1n313 : Verified (leaf row1 352000 547000 949850) (-69) 19 4096 :=
  ⟨(.split (.box (-139) 37 8192) (.box (-139) 39 8192) (.box (-137) 37 8192) (.box (-137) 39 8192)),by decide +kernel⟩

private theorem part1n289 : Verified (leaf row1 352000 547000 949850) (-35) 9 2048 :=
  branch (-35) 9 2048 part1n290 part1n295 part1n296 part1n313

private theorem part1n314 : Verified (leaf row1 352000 547000 949850) (-35) 11 2048 :=
  ⟨(.split (.box (-71) 21 4096) (.box (-71) 23 4096) (.box (-69) 21 4096) (.box (-69) 23 4096)),by decide +kernel⟩

private theorem part1n315 : Verified (leaf row1 352000 547000 949850) (-33) 9 2048 :=
  ⟨(.split (.split (.box (-135) 33 8192) (.box (-135) 35 8192) (.box (-133) 33 8192) (.box (-133) 35 8192)) (.box (-67) 19 4096) (.box (-65) 17 4096) (.box (-65) 19 4096)),by decide +kernel⟩

private theorem part1n316 : Verified (leaf row1 352000 547000 949850) (-33) 11 2048 :=
  ⟨(.box (-33) 11 2048),by decide +kernel⟩

private theorem part1n288 : Verified (leaf row1 352000 547000 949850) (-17) 5 1024 :=
  branch (-17) 5 1024 part1n289 part1n314 part1n315 part1n316

private theorem part1n317 : Verified (leaf row1 352000 547000 949850) (-17) 7 1024 :=
  ⟨(.split (.box (-35) 13 2048) (.box (-35) 15 2048) (.box (-33) 13 2048) (.box (-33) 15 2048)),by decide +kernel⟩

private theorem part1n285 : Verified (leaf row1 352000 547000 949850) (-9) 3 512 :=
  branch (-9) 3 512 part1n286 part1n287 part1n288 part1n317

private theorem part1n265 : Verified (leaf row1 352000 547000 949850) (-5) 1 256 :=
  branch (-5) 1 256 part1n266 part1n267 part1n268 part1n285

private theorem part1n318 : Verified (leaf row1 352000 547000 949850) (-5) 3 256 :=
  ⟨(.split (.split (.box (-23) 9 1024) (.box (-23) 11 1024) (.box (-21) 9 1024) (.box (-21) 11 1024)) (.split (.box (-23) 13 1024) (.box (-23) 15 1024) (.box (-21) 13 1024) (.box (-21) 15 1024)) (.split (.box (-19) 9 1024) (.box (-19) 11 1024) (.box (-17) 9 1024) (.box (-17) 11 1024)) (.box (-9) 7 512)),by decide +kernel⟩

private theorem part1n262 : Verified (leaf row1 352000 547000 949850) (-3) 1 128 :=
  branch (-3) 1 128 part1n263 part1n264 part1n265 part1n318

private theorem part1n320 : Verified (leaf row1 352000 547000 949850) (-7) 5 256 :=
  ⟨(.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)),by decide +kernel⟩

private theorem part1n321 : Verified (leaf row1 352000 547000 949850) (-7) 7 256 :=
  ⟨(.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)),by decide +kernel⟩

private theorem part1n322 : Verified (leaf row1 352000 547000 949850) (-5) 5 256 :=
  ⟨(.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)),by decide +kernel⟩

private theorem part1n323 : Verified (leaf row1 352000 547000 949850) (-5) 7 256 :=
  ⟨(.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512)),by decide +kernel⟩

private theorem part1n319 : Verified (leaf row1 352000 547000 949850) (-3) 3 128 :=
  branch (-3) 3 128 part1n320 part1n321 part1n322 part1n323

private theorem part1n326 : Verified (leaf row1 352000 547000 949850) (-7) 1 512 :=
  ⟨(.split (.box (-15) 1 1024) (.split (.box (-31) 5 2048) (.box (-31) 7 2048) (.box (-29) 5 2048) (.box (-29) 7 2048)) (.box (-13) 1 1024) (.box (-13) 3 1024)),by decide +kernel⟩

private theorem part1n327 : Verified (leaf row1 352000 547000 949850) (-7) 3 512 :=
  ⟨(.split (.split (.split (.box (-63) 17 4096) (.box (-63) 19 4096) (.box (-61) 17 4096) (.box (-61) 19 4096)) (.box (-31) 11 2048) (.box (-29) 9 2048) (.box (-29) 11 2048)) (.box (-15) 7 1024) (.box (-13) 5 1024) (.box (-13) 7 1024)),by decide +kernel⟩

private theorem part1n328 : Verified (leaf row1 352000 547000 949850) (-5) 1 512 :=
  ⟨(.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)),by decide +kernel⟩

private theorem part1n329 : Verified (leaf row1 352000 547000 949850) (-5) 3 512 :=
  ⟨(.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024)),by decide +kernel⟩

private theorem part1n325 : Verified (leaf row1 352000 547000 949850) (-3) 1 256 :=
  branch (-3) 1 256 part1n326 part1n327 part1n328 part1n329

private theorem part1n330 : Verified (leaf row1 352000 547000 949850) (-3) 3 256 :=
  ⟨(.split (.split (.box (-15) 9 1024) (.box (-15) 11 1024) (.box (-13) 9 1024) (.box (-13) 11 1024)) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem part1n332 : Verified (leaf row1 352000 547000 949850) (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem part1n333 : Verified (leaf row1 352000 547000 949850) (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem part1n335 : Verified (leaf row1 352000 547000 949850) (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem part1n336 : Verified (leaf row1 352000 547000 949850) (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem part1n339 : Verified (leaf row1 352000 547000 949850) (-7) 1 4096 :=
  ⟨(.split (.box (-15) 1 8192) (.box (-15) 3 8192) (.box (-13) 1 8192) (.box (-13) 3 8192)),by decide +kernel⟩

private theorem part1n340 : Verified (leaf row1 352000 547000 949850) (-7) 3 4096 :=
  ⟨(.box (-7) 3 4096),by decide +kernel⟩

private theorem part1n342 : Verified (leaf row1 352000 547000 949850) (-11) 1 8192 :=
  ⟨(.split (.box (-23) 1 16384) (.box (-23) 3 16384) (.split (.box (-43) 1 32768) (.box (-43) 3 32768) (.split (.box (-83) 1 65536) (.box (-83) 3 65536) (.box (-81) 1 65536) (.box (-81) 3 65536)) (.box (-41) 3 32768)) (.split (.box (-43) 5 32768) (.box (-43) 7 32768) (.box (-41) 5 32768) (.box (-41) 7 32768))),by decide +kernel⟩

private theorem part1n343 : Verified (leaf row1 352000 547000 949850) (-11) 3 8192 :=
  ⟨(.split (.box (-23) 5 16384) (.box (-23) 7 16384) (.box (-21) 5 16384) (.box (-21) 7 16384)),by decide +kernel⟩

private theorem part1n345 : Verified (leaf row1 352000 547000 949850) (-19) 1 16384 :=
  ⟨(.split (.split (.box (-79) 1 65536) (.box (-79) 3 65536) (.box (-77) 1 65536) (.box (-77) 3 65536)) (.split (.box (-79) 5 65536) (.box (-79) 7 65536) (.box (-77) 5 65536) (.box (-77) 7 65536)) (.split (.box (-75) 1 65536) (.box (-75) 3 65536) (.box (-73) 1 65536) (.box (-73) 3 65536)) (.box (-37) 3 32768)),by decide +kernel⟩

private theorem part1n346 : Verified (leaf row1 352000 547000 949850) (-19) 3 16384 :=
  ⟨(.split (.box (-39) 5 32768) (.box (-39) 7 32768) (.split (.box (-75) 9 65536) (.box (-75) 11 65536) (.box (-73) 9 65536) (.box (-73) 11 65536)) (.box (-37) 7 32768)),by decide +kernel⟩

private theorem part1n347 : Verified (leaf row1 352000 547000 949850) (-17) 1 16384 :=
  ⟨(.split (.box (-35) 1 32768) (.split (.box (-71) 5 65536) (.box (-71) 7 65536) (.box (-69) 5 65536) (.box (-69) 7 65536)) (.box (-33) 1 32768) (.box (-33) 3 32768)),by decide +kernel⟩

private theorem part1n348 : Verified (leaf row1 352000 547000 949850) (-17) 3 16384 :=
  ⟨(.split (.box (-35) 5 32768) (.box (-35) 7 32768) (.box (-33) 5 32768) (.box (-33) 7 32768)),by decide +kernel⟩

private theorem part1n344 : Verified (leaf row1 352000 547000 949850) (-9) 1 8192 :=
  branch (-9) 1 8192 part1n345 part1n346 part1n347 part1n348

private theorem part1n349 : Verified (leaf row1 352000 547000 949850) (-9) 3 8192 :=
  ⟨(.split (.split (.box (-39) 9 32768) (.box (-39) 11 32768) (.box (-37) 9 32768) (.box (-37) 11 32768)) (.box (-19) 7 16384) (.split (.box (-35) 9 32768) (.box (-35) 11 32768) (.box (-33) 9 32768) (.box (-33) 11 32768)) (.split (.box (-35) 13 32768) (.box (-35) 15 32768) (.box (-33) 13 32768) (.box (-33) 15 32768))),by decide +kernel⟩

private theorem part1n341 : Verified (leaf row1 352000 547000 949850) (-5) 1 4096 :=
  branch (-5) 1 4096 part1n342 part1n343 part1n344 part1n349

private theorem part1n350 : Verified (leaf row1 352000 547000 949850) (-5) 3 4096 :=
  ⟨(.split (.box (-11) 5 8192) (.box (-11) 7 8192) (.split (.box (-19) 9 16384) (.box (-19) 11 16384) (.split (.box (-35) 17 32768) (.box (-35) 19 32768) (.box (-33) 17 32768) (.box (-33) 19 32768)) (.box (-17) 11 16384)) (.split (.box (-19) 13 16384) (.box (-19) 15 16384) (.box (-17) 13 16384) (.box (-17) 15 16384))),by decide +kernel⟩

private theorem part1n338 : Verified (leaf row1 352000 547000 949850) (-3) 1 2048 :=
  branch (-3) 1 2048 part1n339 part1n340 part1n341 part1n350

private theorem part1n351 : Verified (leaf row1 352000 547000 949850) (-3) 3 2048 :=
  ⟨(.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.split (.box (-11) 9 8192) (.box (-11) 11 8192) (.box (-9) 9 8192) (.box (-9) 11 8192)) (.box (-5) 7 4096)),by decide +kernel⟩

private theorem part1n354 : Verified (leaf row1 352000 547000 949850) (-7) 1 8192 :=
  ⟨(.split (.box (-15) 1 16384) (.split (.box (-31) 5 32768) (.box (-31) 7 32768) (.box (-29) 5 32768) (.box (-29) 7 32768)) (.box (-13) 1 16384) (.box (-13) 3 16384)),by decide +kernel⟩

private theorem part1n355 : Verified (leaf row1 352000 547000 949850) (-7) 3 8192 :=
  ⟨(.split (.split (.box (-31) 9 32768) (.box (-31) 11 32768) (.box (-29) 9 32768) (.box (-29) 11 32768)) (.split (.box (-31) 13 32768) (.box (-31) 15 32768) (.box (-29) 13 32768) (.box (-29) 15 32768)) (.box (-13) 5 16384) (.split (.box (-27) 13 32768) (.box (-27) 15 32768) (.box (-25) 13 32768) (.box (-25) 15 32768))),by decide +kernel⟩

private theorem part1n356 : Verified (leaf row1 352000 547000 949850) (-5) 1 8192 :=
  ⟨(.box (-5) 1 8192),by decide +kernel⟩

private theorem part1n357 : Verified (leaf row1 352000 547000 949850) (-5) 3 8192 :=
  ⟨(.split (.box (-11) 5 16384) (.box (-11) 7 16384) (.box (-9) 5 16384) (.box (-9) 7 16384)),by decide +kernel⟩

private theorem part1n353 : Verified (leaf row1 352000 547000 949850) (-3) 1 4096 :=
  branch (-3) 1 4096 part1n354 part1n355 part1n356 part1n357

private theorem part1n359 : Verified (leaf row1 352000 547000 949850) (-7) 5 8192 :=
  ⟨(.split (.split (.box (-31) 17 32768) (.box (-31) 19 32768) (.box (-29) 17 32768) (.box (-29) 19 32768)) (.split (.box (-31) 21 32768) (.box (-31) 23 32768) (.box (-29) 21 32768) (.box (-29) 23 32768)) (.split (.box (-27) 17 32768) (.box (-27) 19 32768) (.box (-25) 17 32768) (.box (-25) 19 32768)) (.box (-13) 11 16384)),by decide +kernel⟩

private theorem part1n360 : Verified (leaf row1 352000 547000 949850) (-7) 7 8192 :=
  ⟨(.split (.box (-15) 13 16384) (.box (-15) 15 16384) (.split (.box (-27) 25 32768) (.box (-27) 27 32768) (.box (-25) 25 32768) (.box (-25) 27 32768)) (.split (.box (-27) 29 32768) (.box (-27) 31 32768) (.box (-25) 29 32768) (.box (-25) 31 32768))),by decide +kernel⟩

private theorem part1n361 : Verified (leaf row1 352000 547000 949850) (-5) 5 8192 :=
  ⟨(.split (.box (-11) 9 16384) (.split (.box (-23) 21 32768) (.box (-23) 23 32768) (.box (-21) 21 32768) (.box (-21) 23 32768)) (.box (-9) 9 16384) (.box (-9) 11 16384)),by decide +kernel⟩

private theorem part1n362 : Verified (leaf row1 352000 547000 949850) (-5) 7 8192 :=
  ⟨(.split (.split (.box (-23) 25 32768) (.box (-23) 27 32768) (.box (-21) 25 32768) (.box (-21) 27 32768)) (.box (-11) 15 16384) (.box (-9) 13 16384) (.split (.box (-19) 29 32768) (.box (-19) 31 32768) (.box (-17) 29 32768) (.box (-17) 31 32768))),by decide +kernel⟩

private theorem part1n358 : Verified (leaf row1 352000 547000 949850) (-3) 3 4096 :=
  branch (-3) 3 4096 part1n359 part1n360 part1n361 part1n362

private theorem part1n363 : Verified (leaf row1 352000 547000 949850) (-1) 1 4096 :=
  ⟨(.split (.box (-3) 1 8192) (.box (-3) 3 8192) (.box (-1) 1 8192) (.box (-1) 3 8192)),by decide +kernel⟩

private theorem part1n364 : Verified (leaf row1 352000 547000 949850) (-1) 3 4096 :=
  ⟨(.split (.box (-3) 5 8192) (.split (.box (-7) 13 16384) (.box (-7) 15 16384) (.box (-5) 13 16384) (.box (-5) 15 16384)) (.box (-1) 5 8192) (.box (-1) 7 8192)),by decide +kernel⟩

private theorem part1n352 : Verified (leaf row1 352000 547000 949850) (-1) 1 2048 :=
  branch (-1) 1 2048 part1n353 part1n358 part1n363 part1n364

private theorem part1n367 : Verified (leaf row1 352000 547000 949850) (-7) 9 8192 :=
  ⟨(.split (.box (-15) 17 16384) (.box (-15) 19 16384) (.box (-13) 17 16384) (.box (-13) 19 16384)),by decide +kernel⟩

private theorem part1n368 : Verified (leaf row1 352000 547000 949850) (-7) 11 8192 :=
  ⟨(.split (.box (-15) 21 16384) (.box (-15) 23 16384) (.box (-13) 21 16384) (.box (-13) 23 16384)),by decide +kernel⟩

private theorem part1n369 : Verified (leaf row1 352000 547000 949850) (-5) 9 8192 :=
  ⟨(.split (.split (.box (-23) 33 32768) (.box (-23) 35 32768) (.box (-21) 33 32768) (.box (-21) 35 32768)) (.split (.box (-23) 37 32768) (.box (-23) 39 32768) (.box (-21) 37 32768) (.box (-21) 39 32768)) (.split (.box (-19) 33 32768) (.box (-19) 35 32768) (.box (-17) 33 32768) (.box (-17) 35 32768)) (.box (-9) 19 16384)),by decide +kernel⟩

private theorem part1n370 : Verified (leaf row1 352000 547000 949850) (-5) 11 8192 :=
  ⟨(.split (.box (-11) 21 16384) (.box (-11) 23 16384) (.split (.box (-19) 41 32768) (.box (-19) 43 32768) (.box (-17) 41 32768) (.box (-17) 43 32768)) (.split (.box (-19) 45 32768) (.box (-19) 47 32768) (.box (-17) 45 32768) (.box (-17) 47 32768))),by decide +kernel⟩

private theorem part1n366 : Verified (leaf row1 352000 547000 949850) (-3) 5 4096 :=
  branch (-3) 5 4096 part1n367 part1n368 part1n369 part1n370

private theorem part1n371 : Verified (leaf row1 352000 547000 949850) (-3) 7 4096 :=
  ⟨(.split (.box (-7) 13 8192) (.box (-7) 15 8192) (.split (.box (-11) 25 16384) (.box (-11) 27 16384) (.split (.box (-19) 49 32768) (.box (-19) 51 32768) (.box (-17) 49 32768) (.box (-17) 51 32768)) (.box (-9) 27 16384)) (.split (.box (-11) 29 16384) (.box (-11) 31 16384) (.box (-9) 29 16384) (.box (-9) 31 16384))),by decide +kernel⟩

private theorem part1n373 : Verified (leaf row1 352000 547000 949850) (-3) 9 8192 :=
  ⟨(.split (.box (-7) 17 16384) (.split (.box (-15) 37 32768) (.box (-15) 39 32768) (.box (-13) 37 32768) (.box (-13) 39 32768)) (.box (-5) 17 16384) (.box (-5) 19 16384)),by decide +kernel⟩

private theorem part1n374 : Verified (leaf row1 352000 547000 949850) (-3) 11 8192 :=
  ⟨(.split (.split (.box (-15) 41 32768) (.box (-15) 43 32768) (.box (-13) 41 32768) (.box (-13) 43 32768)) (.split (.box (-15) 45 32768) (.box (-15) 47 32768) (.box (-13) 45 32768) (.box (-13) 47 32768)) (.box (-5) 21 16384) (.split (.box (-11) 45 32768) (.box (-11) 47 32768) (.box (-9) 45 32768) (.box (-9) 47 32768))),by decide +kernel⟩

private theorem part1n375 : Verified (leaf row1 352000 547000 949850) (-1) 9 8192 :=
  ⟨(.box (-1) 9 8192),by decide +kernel⟩

private theorem part1n376 : Verified (leaf row1 352000 547000 949850) (-1) 11 8192 :=
  ⟨(.split (.box (-3) 21 16384) (.box (-3) 23 16384) (.box (-1) 21 16384) (.box (-1) 23 16384)),by decide +kernel⟩

private theorem part1n372 : Verified (leaf row1 352000 547000 949850) (-1) 5 4096 :=
  branch (-1) 5 4096 part1n373 part1n374 part1n375 part1n376

private theorem part1n379 : Verified (leaf row1 352000 547000 949850) (-7) 25 16384 :=
  ⟨(.split (.box (-15) 49 32768) (.box (-15) 51 32768) (.box (-13) 49 32768) (.box (-13) 51 32768)),by decide +kernel⟩

private theorem part1n380 : Verified (leaf row1 352000 547000 949850) (-7) 27 16384 :=
  ⟨(.split (.box (-15) 53 32768) (.box (-15) 55 32768) (.split (.box (-27) 105 65536) (.box (-27) 107 65536) (.box (-25) 105 65536) (.box (-25) 107 65536)) (.box (-13) 55 32768)),by decide +kernel⟩

private theorem part1n381 : Verified (leaf row1 352000 547000 949850) (-5) 25 16384 :=
  ⟨(.split (.box (-11) 49 32768) (.split (.box (-23) 101 65536) (.box (-23) 103 65536) (.box (-21) 101 65536) (.box (-21) 103 65536)) (.box (-9) 49 32768) (.box (-9) 51 32768)),by decide +kernel⟩

private theorem part1n382 : Verified (leaf row1 352000 547000 949850) (-5) 27 16384 :=
  ⟨(.split (.box (-11) 53 32768) (.split (.box (-23) 109 65536) (.box (-23) 111 65536) (.box (-21) 109 65536) (.box (-21) 111 65536)) (.split (.box (-19) 105 65536) (.box (-19) 107 65536) (.box (-17) 105 65536) (.box (-17) 107 65536)) (.split (.box (-19) 109 65536) (.box (-19) 111 65536) (.box (-17) 109 65536) (.box (-17) 111 65536))),by decide +kernel⟩

private theorem part1n378 : Verified (leaf row1 352000 547000 949850) (-3) 13 8192 :=
  branch (-3) 13 8192 part1n379 part1n380 part1n381 part1n382

private theorem part1n384 : Verified (leaf row1 352000 547000 949850) (-7) 29 16384 :=
  ⟨(.split (.box (-15) 57 32768) (.box (-15) 59 32768) (.box (-13) 57 32768) (.box (-13) 59 32768)),by decide +kernel⟩

private theorem part1n385 : Verified (leaf row1 352000 547000 949850) (-7) 31 16384 :=
  ⟨(.split (.box (-15) 61 32768) (.box (-15) 63 32768) (.box (-13) 61 32768) (.box (-13) 63 32768)),by decide +kernel⟩

private theorem part1n387 : Verified (leaf row1 352000 547000 949850) (-11) 57 32768 :=
  ⟨(.split (.box (-23) 113 65536) (.box (-23) 115 65536) (.box (-21) 113 65536) (.box (-21) 115 65536)),by decide +kernel⟩

private theorem part1n388 : Verified (leaf row1 352000 547000 949850) (-11) 59 32768 :=
  ⟨(.split (.box (-23) 117 65536) (.box (-23) 119 65536) (.box (-21) 117 65536) (.box (-21) 119 65536)),by decide +kernel⟩

private theorem part1n389 : Verified (leaf row1 352000 547000 949850) (-9) 57 32768 :=
  ⟨(.split (.box (-19) 113 65536) (.box (-19) 115 65536) (.box (-17) 113 65536) (.box (-17) 115 65536)),by decide +kernel⟩

private theorem part1n390 : Verified (leaf row1 352000 547000 949850) (-9) 59 32768 :=
  ⟨(.split (.box (-19) 117 65536) (.box (-19) 119 65536) (.box (-17) 117 65536) (.box (-17) 119 65536)),by decide +kernel⟩

private theorem part1n386 : Verified (leaf row1 352000 547000 949850) (-5) 29 16384 :=
  branch (-5) 29 16384 part1n387 part1n388 part1n389 part1n390

private theorem part1n392 : Verified (leaf row1 352000 547000 949850) (-11) 61 32768 :=
  ⟨(.split (.box (-23) 121 65536) (.box (-23) 123 65536) (.box (-21) 121 65536) (.box (-21) 123 65536)),by decide +kernel⟩

private theorem part1n393 : Verified (leaf row1 352000 547000 949850) (-11) 63 32768 :=
  ⟨(.box (-11) 63 32768),by decide +kernel⟩

private theorem part1n394 : Verified (leaf row1 352000 547000 949850) (-9) 61 32768 :=
  ⟨(.split (.box (-19) 121 65536) (.box (-19) 123 65536) (.box (-17) 121 65536) (.split (.box (-35) 245 131072) (.box (-35) 247 131072) (.box (-33) 245 131072) (.box (-33) 247 131072))),by decide +kernel⟩

private theorem part1n395 : Verified (leaf row1 352000 547000 949850) (-9) 63 32768 :=
  ⟨(.split (.box (-19) 125 65536) (.box (-19) 127 65536) (.box (-17) 125 65536) (.box (-17) 127 65536)),by decide +kernel⟩

private theorem part1n391 : Verified (leaf row1 352000 547000 949850) (-5) 31 16384 :=
  branch (-5) 31 16384 part1n392 part1n393 part1n394 part1n395

private theorem part1n383 : Verified (leaf row1 352000 547000 949850) (-3) 15 8192 :=
  branch (-3) 15 8192 part1n384 part1n385 part1n386 part1n391

private theorem part1n396 : Verified (leaf row1 352000 547000 949850) (-1) 13 8192 :=
  ⟨(.split (.box (-3) 25 16384) (.split (.box (-7) 53 32768) (.box (-7) 55 32768) (.box (-5) 53 32768) (.box (-5) 55 32768)) (.box (-1) 25 16384) (.box (-1) 27 16384)),by decide +kernel⟩

private theorem part1n398 : Verified (leaf row1 352000 547000 949850) (-3) 29 16384 :=
  ⟨(.split (.split (.box (-15) 113 65536) (.box (-15) 115 65536) (.box (-13) 113 65536) (.box (-13) 115 65536)) (.split (.box (-15) 117 65536) (.box (-15) 119 65536) (.box (-13) 117 65536) (.box (-13) 119 65536)) (.box (-5) 57 32768) (.box (-5) 59 32768)),by decide +kernel⟩

private theorem part1n400 : Verified (leaf row1 352000 547000 949850) (-7) 61 32768 :=
  ⟨(.split (.split (.box (-31) 241 131072) (.box (-31) 243 131072) (.box (-29) 241 131072) (.box (-29) 243 131072)) (.box (-15) 123 65536) (.box (-13) 121 65536) (.box (-13) 123 65536)),by decide +kernel⟩

private theorem part1n401 : Verified (leaf row1 352000 547000 949850) (-7) 63 32768 :=
  ⟨(.split (.box (-15) 125 65536) (.split (.box (-31) 253 131072) (.box (-31) 255 131072) (.box (-29) 253 131072) (.box (-29) 255 131072)) (.split (.box (-27) 249 131072) (.box (-27) 251 131072) (.box (-25) 249 131072) (.box (-25) 251 131072)) (.split (.box (-27) 253 131072) (.box (-27) 255 131072) (.box (-25) 253 131072) (.box (-25) 255 131072))),by decide +kernel⟩

private theorem part1n402 : Verified (leaf row1 352000 547000 949850) (-5) 61 32768 :=
  ⟨(.split (.box (-11) 121 65536) (.box (-11) 123 65536) (.box (-9) 121 65536) (.box (-9) 123 65536)),by decide +kernel⟩

private theorem part1n403 : Verified (leaf row1 352000 547000 949850) (-5) 63 32768 :=
  ⟨(.split (.box (-11) 125 65536) (.box (-11) 127 65536) (.box (-9) 125 65536) (.box (-9) 127 65536)),by decide +kernel⟩

private theorem part1n399 : Verified (leaf row1 352000 547000 949850) (-3) 31 16384 :=
  branch (-3) 31 16384 part1n400 part1n401 part1n402 part1n403

private theorem part1n404 : Verified (leaf row1 352000 547000 949850) (-1) 29 16384 :=
  ⟨(.box (-1) 29 16384),by decide +kernel⟩

private theorem part1n405 : Verified (leaf row1 352000 547000 949850) (-1) 31 16384 :=
  ⟨(.split (.box (-3) 61 32768) (.box (-3) 63 32768) (.box (-1) 61 32768) (.box (-1) 63 32768)),by decide +kernel⟩

private theorem part1n397 : Verified (leaf row1 352000 547000 949850) (-1) 15 8192 :=
  branch (-1) 15 8192 part1n398 part1n399 part1n404 part1n405

private theorem part1n377 : Verified (leaf row1 352000 547000 949850) (-1) 7 4096 :=
  branch (-1) 7 4096 part1n378 part1n383 part1n396 part1n397

private theorem part1n365 : Verified (leaf row1 352000 547000 949850) (-1) 3 2048 :=
  branch (-1) 3 2048 part1n366 part1n371 part1n372 part1n377

private theorem part1n337 : Verified (leaf row1 352000 547000 949850) (-1) 1 1024 :=
  branch (-1) 1 1024 part1n338 part1n351 part1n352 part1n365

private theorem part1n407 : Verified (leaf row1 352000 547000 949850) (-3) 5 2048 :=
  ⟨(.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)),by decide +kernel⟩

private theorem part1n408 : Verified (leaf row1 352000 547000 949850) (-3) 7 2048 :=
  ⟨(.box (-3) 7 2048),by decide +kernel⟩

private theorem part1n410 : Verified (leaf row1 352000 547000 949850) (-3) 9 4096 :=
  ⟨(.split (.box (-7) 17 8192) (.box (-7) 19 8192) (.box (-5) 17 8192) (.box (-5) 19 8192)),by decide +kernel⟩

private theorem part1n411 : Verified (leaf row1 352000 547000 949850) (-3) 11 4096 :=
  ⟨(.split (.box (-7) 21 8192) (.box (-7) 23 8192) (.box (-5) 21 8192) (.box (-5) 23 8192)),by decide +kernel⟩

private theorem part1n413 : Verified (leaf row1 352000 547000 949850) (-3) 17 8192 :=
  ⟨(.split (.box (-7) 33 16384) (.box (-7) 35 16384) (.split (.box (-11) 65 32768) (.box (-11) 67 32768) (.split (.box (-19) 129 65536) (.box (-19) 131 65536) (.box (-17) 129 65536) (.box (-17) 131 65536)) (.box (-9) 67 32768)) (.split (.box (-11) 69 32768) (.box (-11) 71 32768) (.box (-9) 69 32768) (.box (-9) 71 32768))),by decide +kernel⟩

private theorem part1n414 : Verified (leaf row1 352000 547000 949850) (-3) 19 8192 :=
  ⟨(.split (.box (-7) 37 16384) (.box (-7) 39 16384) (.box (-5) 37 16384) (.box (-5) 39 16384)),by decide +kernel⟩

private theorem part1n417 : Verified (leaf row1 352000 547000 949850) (-7) 65 32768 :=
  ⟨(.split (.split (.box (-31) 257 131072) (.box (-31) 259 131072) (.box (-29) 257 131072) (.box (-29) 259 131072)) (.box (-15) 131 65536) (.box (-13) 129 65536) (.split (.box (-27) 261 131072) (.box (-27) 263 131072) (.box (-25) 261 131072) (.box (-25) 263 131072))),by decide +kernel⟩

private theorem part1n418 : Verified (leaf row1 352000 547000 949850) (-7) 67 32768 :=
  ⟨(.split (.box (-15) 133 65536) (.box (-15) 135 65536) (.split (.box (-27) 265 131072) (.box (-27) 267 131072) (.box (-25) 265 131072) (.box (-25) 267 131072)) (.box (-13) 135 65536)),by decide +kernel⟩

private theorem part1n419 : Verified (leaf row1 352000 547000 949850) (-5) 65 32768 :=
  ⟨(.split (.split (.box (-23) 257 131072) (.box (-23) 259 131072) (.box (-21) 257 131072) (.box (-21) 259 131072)) (.split (.box (-23) 261 131072) (.box (-23) 263 131072) (.box (-21) 261 131072) (.box (-21) 263 131072)) (.box (-9) 129 65536) (.box (-9) 131 65536)),by decide +kernel⟩

private theorem part1n420 : Verified (leaf row1 352000 547000 949850) (-5) 67 32768 :=
  ⟨(.split (.box (-11) 133 65536) (.box (-11) 135 65536) (.box (-9) 133 65536) (.box (-9) 135 65536)),by decide +kernel⟩

private theorem part1n416 : Verified (leaf row1 352000 547000 949850) (-3) 33 16384 :=
  branch (-3) 33 16384 part1n417 part1n418 part1n419 part1n420

private theorem part1n421 : Verified (leaf row1 352000 547000 949850) (-3) 35 16384 :=
  ⟨(.split (.split (.box (-15) 137 65536) (.box (-15) 139 65536) (.box (-13) 137 65536) (.box (-13) 139 65536)) (.box (-7) 71 32768) (.split (.box (-11) 137 65536) (.box (-11) 139 65536) (.box (-9) 137 65536) (.box (-9) 139 65536)) (.split (.box (-11) 141 65536) (.box (-11) 143 65536) (.box (-9) 141 65536) (.box (-9) 143 65536))),by decide +kernel⟩

private theorem part1n422 : Verified (leaf row1 352000 547000 949850) (-1) 33 16384 :=
  ⟨(.split (.box (-3) 65 32768) (.split (.box (-7) 133 65536) (.box (-7) 135 65536) (.box (-5) 133 65536) (.box (-5) 135 65536)) (.box (-1) 65 32768) (.box (-1) 67 32768)),by decide +kernel⟩

private theorem part1n423 : Verified (leaf row1 352000 547000 949850) (-1) 35 16384 :=
  ⟨(.split (.split (.box (-7) 137 65536) (.box (-7) 139 65536) (.box (-5) 137 65536) (.box (-5) 139 65536)) (.split (.box (-7) 141 65536) (.box (-7) 143 65536) (.box (-5) 141 65536) (.box (-5) 143 65536)) (.box (-1) 69 32768) (.box (-1) 71 32768)),by decide +kernel⟩

private theorem part1n415 : Verified (leaf row1 352000 547000 949850) (-1) 17 8192 :=
  branch (-1) 17 8192 part1n416 part1n421 part1n422 part1n423

private theorem part1n425 : Verified (leaf row1 352000 547000 949850) (-3) 37 16384 :=
  ⟨(.split (.box (-7) 73 32768) (.box (-7) 75 32768) (.split (.box (-11) 145 65536) (.box (-11) 147 65536) (.box (-9) 145 65536) (.box (-9) 147 65536)) (.box (-5) 75 32768)),by decide +kernel⟩

private theorem part1n426 : Verified (leaf row1 352000 547000 949850) (-3) 39 16384 :=
  ⟨(.split (.box (-7) 77 32768) (.box (-7) 79 32768) (.box (-5) 77 32768) (.box (-5) 79 32768)),by decide +kernel⟩

private theorem part1n427 : Verified (leaf row1 352000 547000 949850) (-1) 37 16384 :=
  ⟨(.split (.box (-3) 73 32768) (.box (-3) 75 32768) (.box (-1) 73 32768) (.box (-1) 75 32768)),by decide +kernel⟩

private theorem part1n428 : Verified (leaf row1 352000 547000 949850) (-1) 39 16384 :=
  ⟨(.split (.box (-3) 77 32768) (.box (-3) 79 32768) (.box (-1) 77 32768) (.box (-1) 79 32768)),by decide +kernel⟩

private theorem part1n424 : Verified (leaf row1 352000 547000 949850) (-1) 19 8192 :=
  branch (-1) 19 8192 part1n425 part1n426 part1n427 part1n428

private theorem part1n412 : Verified (leaf row1 352000 547000 949850) (-1) 9 4096 :=
  branch (-1) 9 4096 part1n413 part1n414 part1n415 part1n424

private theorem part1n430 : Verified (leaf row1 352000 547000 949850) (-3) 21 8192 :=
  ⟨(.split (.box (-7) 41 16384) (.box (-7) 43 16384) (.box (-5) 41 16384) (.box (-5) 43 16384)),by decide +kernel⟩

private theorem part1n431 : Verified (leaf row1 352000 547000 949850) (-3) 23 8192 :=
  ⟨(.box (-3) 23 8192),by decide +kernel⟩

private theorem part1n432 : Verified (leaf row1 352000 547000 949850) (-1) 21 8192 :=
  ⟨(.split (.box (-3) 41 16384) (.box (-3) 43 16384) (.split (.box (-3) 81 32768) (.box (-3) 83 32768) (.box (-1) 81 32768) (.box (-1) 83 32768)) (.split (.box (-3) 85 32768) (.box (-3) 87 32768) (.box (-1) 85 32768) (.box (-1) 87 32768))),by decide +kernel⟩

private theorem part1n433 : Verified (leaf row1 352000 547000 949850) (-1) 23 8192 :=
  ⟨(.split (.box (-3) 45 16384) (.box (-3) 47 16384) (.box (-1) 45 16384) (.box (-1) 47 16384)),by decide +kernel⟩

private theorem part1n429 : Verified (leaf row1 352000 547000 949850) (-1) 11 4096 :=
  branch (-1) 11 4096 part1n430 part1n431 part1n432 part1n433

private theorem part1n409 : Verified (leaf row1 352000 547000 949850) (-1) 5 2048 :=
  branch (-1) 5 2048 part1n410 part1n411 part1n412 part1n429

private theorem part1n434 : Verified (leaf row1 352000 547000 949850) (-1) 7 2048 :=
  ⟨(.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.split (.box (-3) 25 8192) (.box (-3) 27 8192) (.split (.box (-3) 49 16384) (.box (-3) 51 16384) (.box (-1) 49 16384) (.box (-1) 51 16384)) (.box (-1) 27 8192)) (.split (.box (-3) 29 8192) (.box (-3) 31 8192) (.box (-1) 29 8192) (.box (-1) 31 8192))),by decide +kernel⟩

private theorem part1n406 : Verified (leaf row1 352000 547000 949850) (-1) 3 1024 :=
  branch (-1) 3 1024 part1n407 part1n408 part1n409 part1n434

private theorem part1n334 : Verified (leaf row1 352000 547000 949850) (-1) 1 512 :=
  branch (-1) 1 512 part1n335 part1n336 part1n337 part1n406

private theorem part1n436 : Verified (leaf row1 352000 547000 949850) (-3) 5 1024 :=
  ⟨(.box (-3) 5 1024),by decide +kernel⟩

private theorem part1n437 : Verified (leaf row1 352000 547000 949850) (-3) 7 1024 :=
  ⟨(.box (-3) 7 1024),by decide +kernel⟩

private theorem part1n438 : Verified (leaf row1 352000 547000 949850) (-1) 5 1024 :=
  ⟨(.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.split (.box (-3) 21 4096) (.box (-3) 23 4096) (.box (-1) 21 4096) (.box (-1) 23 4096))),by decide +kernel⟩

private theorem part1n439 : Verified (leaf row1 352000 547000 949850) (-1) 7 1024 :=
  ⟨(.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048)),by decide +kernel⟩

private theorem part1n435 : Verified (leaf row1 352000 547000 949850) (-1) 3 512 :=
  branch (-1) 3 512 part1n436 part1n437 part1n438 part1n439

private theorem part1n331 : Verified (leaf row1 352000 547000 949850) (-1) 1 256 :=
  branch (-1) 1 256 part1n332 part1n333 part1n334 part1n435

private theorem part1n441 : Verified (leaf row1 352000 547000 949850) (-3) 5 512 :=
  ⟨(.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)),by decide +kernel⟩

private theorem part1n442 : Verified (leaf row1 352000 547000 949850) (-3) 7 512 :=
  ⟨(.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)),by decide +kernel⟩

private theorem part1n443 : Verified (leaf row1 352000 547000 949850) (-1) 5 512 :=
  ⟨(.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.split (.box (-3) 21 2048) (.box (-3) 23 2048) (.box (-1) 21 2048) (.box (-1) 23 2048))),by decide +kernel⟩

private theorem part1n444 : Verified (leaf row1 352000 547000 949850) (-1) 7 512 :=
  ⟨(.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024)),by decide +kernel⟩

private theorem part1n440 : Verified (leaf row1 352000 547000 949850) (-1) 3 256 :=
  branch (-1) 3 256 part1n441 part1n442 part1n443 part1n444

private theorem part1n324 : Verified (leaf row1 352000 547000 949850) (-1) 1 128 :=
  branch (-1) 1 128 part1n325 part1n330 part1n331 part1n440

private theorem part1n446 : Verified (leaf row1 352000 547000 949850) (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem part1n447 : Verified (leaf row1 352000 547000 949850) (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem part1n448 : Verified (leaf row1 352000 547000 949850) (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.box (-1) 21 1024) (.box (-1) 23 1024))),by decide +kernel⟩

private theorem part1n449 : Verified (leaf row1 352000 547000 949850) (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem part1n445 : Verified (leaf row1 352000 547000 949850) (-1) 3 128 :=
  branch (-1) 3 128 part1n446 part1n447 part1n448 part1n449

private theorem part1n261 : Verified (leaf row1 352000 547000 949850) (-1) 1 64 :=
  branch (-1) 1 64 part1n262 part1n319 part1n324 part1n445

private theorem part1n451 : Verified (leaf row1 352000 547000 949850) (-3) 5 128 :=
  ⟨(.split (.box (-7) 9 256) (.box (-7) 11 256) (.box (-5) 9 256) (.box (-5) 11 256)),by decide +kernel⟩

private theorem part1n452 : Verified (leaf row1 352000 547000 949850) (-3) 7 128 :=
  ⟨(.split (.box (-7) 13 256) (.box (-7) 15 256) (.box (-5) 13 256) (.box (-5) 15 256)),by decide +kernel⟩

private theorem part1n454 : Verified (leaf row1 352000 547000 949850) (-3) 9 256 :=
  ⟨(.split (.box (-7) 17 512) (.box (-7) 19 512) (.box (-5) 17 512) (.box (-5) 19 512)),by decide +kernel⟩

private theorem part1n455 : Verified (leaf row1 352000 547000 949850) (-3) 11 256 :=
  ⟨(.split (.box (-7) 21 512) (.box (-7) 23 512) (.box (-5) 21 512) (.box (-5) 23 512)),by decide +kernel⟩

private theorem part1n456 : Verified (leaf row1 352000 547000 949850) (-1) 9 256 :=
  ⟨(.split (.box (-3) 17 512) (.box (-3) 19 512) (.split (.box (-3) 33 1024) (.box (-3) 35 1024) (.box (-1) 33 1024) (.box (-1) 35 1024)) (.split (.box (-3) 37 1024) (.box (-3) 39 1024) (.box (-1) 37 1024) (.box (-1) 39 1024))),by decide +kernel⟩

private theorem part1n457 : Verified (leaf row1 352000 547000 949850) (-1) 11 256 :=
  ⟨(.split (.box (-3) 21 512) (.box (-3) 23 512) (.split (.box (-3) 41 1024) (.box (-3) 43 1024) (.box (-1) 41 1024) (.box (-1) 43 1024)) (.split (.box (-3) 45 1024) (.box (-3) 47 1024) (.box (-1) 45 1024) (.box (-1) 47 1024))),by decide +kernel⟩

private theorem part1n453 : Verified (leaf row1 352000 547000 949850) (-1) 5 128 :=
  branch (-1) 5 128 part1n454 part1n455 part1n456 part1n457

private theorem part1n459 : Verified (leaf row1 352000 547000 949850) (-3) 13 256 :=
  ⟨(.box (-3) 13 256),by decide +kernel⟩

private theorem part1n460 : Verified (leaf row1 352000 547000 949850) (-3) 15 256 :=
  ⟨(.box (-3) 15 256),by decide +kernel⟩

private theorem part1n461 : Verified (leaf row1 352000 547000 949850) (-1) 13 256 :=
  ⟨(.split (.box (-3) 25 512) (.box (-3) 27 512) (.split (.box (-3) 49 1024) (.box (-3) 51 1024) (.box (-1) 49 1024) (.box (-1) 51 1024)) (.split (.box (-3) 53 1024) (.box (-3) 55 1024) (.box (-1) 53 1024) (.box (-1) 55 1024))),by decide +kernel⟩

private theorem part1n462 : Verified (leaf row1 352000 547000 949850) (-1) 15 256 :=
  ⟨(.split (.box (-3) 29 512) (.box (-3) 31 512) (.split (.box (-3) 57 1024) (.box (-3) 59 1024) (.box (-1) 57 1024) (.box (-1) 59 1024)) (.split (.box (-3) 61 1024) (.box (-3) 63 1024) (.box (-1) 61 1024) (.box (-1) 63 1024))),by decide +kernel⟩

private theorem part1n458 : Verified (leaf row1 352000 547000 949850) (-1) 7 128 :=
  branch (-1) 7 128 part1n459 part1n460 part1n461 part1n462

private theorem part1n450 : Verified (leaf row1 352000 547000 949850) (-1) 3 64 :=
  branch (-1) 3 64 part1n451 part1n452 part1n453 part1n458

private theorem part1n246 : Verified (leaf row1 352000 547000 949850) (-1) 1 32 :=
  branch (-1) 1 32 part1n247 part1n256 part1n261 part1n450

private theorem part1n464 : Verified (leaf row1 352000 547000 949850) (-3) 5 64 :=
  ⟨(.split (.box (-7) 9 128) (.box (-7) 11 128) (.split (.box (-11) 17 256) (.box (-11) 19 256) (.box (-9) 17 256) (.box (-9) 19 256)) (.box (-5) 11 128)),by decide +kernel⟩

private theorem part1n465 : Verified (leaf row1 352000 547000 949850) (-3) 7 64 :=
  ⟨(.split (.box (-7) 13 128) (.box (-7) 15 128) (.box (-5) 13 128) (.box (-5) 15 128)),by decide +kernel⟩

private theorem part1n467 : Verified (leaf row1 352000 547000 949850) (-3) 9 128 :=
  ⟨(.split (.box (-7) 17 256) (.box (-7) 19 256) (.box (-5) 17 256) (.box (-5) 19 256)),by decide +kernel⟩

private theorem part1n468 : Verified (leaf row1 352000 547000 949850) (-3) 11 128 :=
  ⟨(.split (.box (-7) 21 256) (.box (-7) 23 256) (.box (-5) 21 256) (.box (-5) 23 256)),by decide +kernel⟩

private theorem part1n470 : Verified (leaf row1 352000 547000 949850) (-3) 17 256 :=
  ⟨(.box (-3) 17 256),by decide +kernel⟩

private theorem part1n471 : Verified (leaf row1 352000 547000 949850) (-3) 19 256 :=
  ⟨(.box (-3) 19 256),by decide +kernel⟩

private theorem part1n472 : Verified (leaf row1 352000 547000 949850) (-1) 17 256 :=
  ⟨(.split (.box (-3) 33 512) (.box (-3) 35 512) (.split (.box (-3) 65 1024) (.box (-3) 67 1024) (.box (-1) 65 1024) (.box (-1) 67 1024)) (.split (.box (-3) 69 1024) (.box (-3) 71 1024) (.box (-1) 69 1024) (.box (-1) 71 1024))),by decide +kernel⟩

private theorem part1n473 : Verified (leaf row1 352000 547000 949850) (-1) 19 256 :=
  ⟨(.split (.box (-3) 37 512) (.box (-3) 39 512) (.split (.box (-3) 73 1024) (.box (-3) 75 1024) (.box (-1) 73 1024) (.box (-1) 75 1024)) (.box (-1) 39 512)),by decide +kernel⟩

private theorem part1n469 : Verified (leaf row1 352000 547000 949850) (-1) 9 128 :=
  branch (-1) 9 128 part1n470 part1n471 part1n472 part1n473

private theorem part1n474 : Verified (leaf row1 352000 547000 949850) (-1) 11 128 :=
  ⟨(.split (.box (-3) 21 256) (.box (-3) 23 256) (.split (.box (-3) 41 512) (.box (-3) 43 512) (.box (-1) 41 512) (.box (-1) 43 512)) (.split (.box (-3) 45 512) (.box (-3) 47 512) (.box (-1) 45 512) (.box (-1) 47 512))),by decide +kernel⟩

private theorem part1n466 : Verified (leaf row1 352000 547000 949850) (-1) 5 64 :=
  branch (-1) 5 64 part1n467 part1n468 part1n469 part1n474

private theorem part1n476 : Verified (leaf row1 352000 547000 949850) (-3) 13 128 :=
  ⟨(.split (.box (-7) 25 256) (.box (-7) 27 256) (.box (-5) 25 256) (.box (-5) 27 256)),by decide +kernel⟩

private theorem part1n477 : Verified (leaf row1 352000 547000 949850) (-3) 15 128 :=
  ⟨(.split (.box (-7) 29 256) (.box (-7) 31 256) (.box (-5) 29 256) (.box (-5) 31 256)),by decide +kernel⟩

private theorem part1n478 : Verified (leaf row1 352000 547000 949850) (-1) 13 128 :=
  ⟨(.split (.box (-3) 25 256) (.box (-3) 27 256) (.split (.box (-3) 49 512) (.box (-3) 51 512) (.box (-1) 49 512) (.box (-1) 51 512)) (.box (-1) 27 256)),by decide +kernel⟩

private theorem part1n479 : Verified (leaf row1 352000 547000 949850) (-1) 15 128 :=
  ⟨(.split (.box (-3) 29 256) (.box (-3) 31 256) (.box (-1) 29 256) (.box (-1) 31 256)),by decide +kernel⟩

private theorem part1n475 : Verified (leaf row1 352000 547000 949850) (-1) 7 64 :=
  branch (-1) 7 64 part1n476 part1n477 part1n478 part1n479

private theorem part1n463 : Verified (leaf row1 352000 547000 949850) (-1) 3 32 :=
  branch (-1) 3 32 part1n464 part1n465 part1n466 part1n475

private theorem part1n235 : Verified (leaf row1 352000 547000 949850) (-1) 1 16 :=
  branch (-1) 1 16 part1n236 part1n241 part1n246 part1n463

private theorem part1n481 : Verified (leaf row1 352000 547000 949850) (-3) 5 32 :=
  ⟨(.split (.box (-7) 9 64) (.box (-7) 11 64) (.split (.box (-11) 17 128) (.box (-11) 19 128) (.box (-9) 17 128) (.box (-9) 19 128)) (.box (-5) 11 64)),by decide +kernel⟩

private theorem part1n482 : Verified (leaf row1 352000 547000 949850) (-3) 7 32 :=
  ⟨(.split (.box (-7) 13 64) (.box (-7) 15 64) (.box (-5) 13 64) (.box (-5) 15 64)),by decide +kernel⟩

private theorem part1n484 : Verified (leaf row1 352000 547000 949850) (-3) 9 64 :=
  ⟨(.split (.box (-7) 17 128) (.box (-7) 19 128) (.box (-5) 17 128) (.box (-5) 19 128)),by decide +kernel⟩

private theorem part1n485 : Verified (leaf row1 352000 547000 949850) (-3) 11 64 :=
  ⟨(.split (.box (-7) 21 128) (.box (-7) 23 128) (.box (-5) 21 128) (.box (-5) 23 128)),by decide +kernel⟩

private theorem part1n486 : Verified (leaf row1 352000 547000 949850) (-1) 9 64 :=
  ⟨(.split (.split (.box (-7) 33 256) (.box (-7) 35 256) (.box (-5) 33 256) (.box (-5) 35 256)) (.split (.box (-7) 37 256) (.box (-7) 39 256) (.box (-5) 37 256) (.box (-5) 39 256)) (.split (.box (-3) 33 256) (.box (-3) 35 256) (.box (-1) 33 256) (.box (-1) 35 256)) (.box (-1) 19 128)),by decide +kernel⟩

private theorem part1n487 : Verified (leaf row1 352000 547000 949850) (-1) 11 64 :=
  ⟨(.split (.split (.box (-7) 41 256) (.box (-7) 43 256) (.box (-5) 41 256) (.box (-5) 43 256)) (.split (.box (-7) 45 256) (.box (-7) 47 256) (.box (-5) 45 256) (.box (-5) 47 256)) (.box (-1) 21 128) (.box (-1) 23 128)),by decide +kernel⟩

private theorem part1n483 : Verified (leaf row1 352000 547000 949850) (-1) 5 32 :=
  branch (-1) 5 32 part1n484 part1n485 part1n486 part1n487

private theorem part1n488 : Verified (leaf row1 352000 547000 949850) (-1) 7 32 :=
  ⟨(.split (.split (.box (-7) 25 128) (.box (-7) 27 128) (.box (-5) 25 128) (.box (-5) 27 128)) (.split (.box (-7) 29 128) (.box (-7) 31 128) (.box (-5) 29 128) (.box (-5) 31 128)) (.split (.box (-3) 25 128) (.box (-3) 27 128) (.box (-1) 25 128) (.box (-1) 27 128)) (.box (-1) 15 64)),by decide +kernel⟩

private theorem part1n480 : Verified (leaf row1 352000 547000 949850) (-1) 3 16 :=
  branch (-1) 3 16 part1n481 part1n482 part1n483 part1n488

private theorem part1n228 : Verified (leaf row1 352000 547000 949850) (-1) 1 8 :=
  branch (-1) 1 8 part1n229 part1n234 part1n235 part1n480

private theorem part1n490 : Verified (leaf row1 352000 547000 949850) (-3) 5 16 :=
  ⟨(.box (-3) 5 16),by decide +kernel⟩

private theorem part1n491 : Verified (leaf row1 352000 547000 949850) (-3) 7 16 :=
  ⟨(.box (-3) 7 16),by decide +kernel⟩

private theorem part1n493 : Verified (leaf row1 352000 547000 949850) (-3) 9 32 :=
  ⟨(.split (.box (-7) 17 64) (.box (-7) 19 64) (.box (-5) 17 64) (.box (-5) 19 64)),by decide +kernel⟩

private theorem part1n494 : Verified (leaf row1 352000 547000 949850) (-3) 11 32 :=
  ⟨(.box (-3) 11 32),by decide +kernel⟩

private theorem part1n495 : Verified (leaf row1 352000 547000 949850) (-1) 9 32 :=
  ⟨(.split (.split (.box (-7) 33 128) (.box (-7) 35 128) (.box (-5) 33 128) (.box (-5) 35 128)) (.split (.box (-7) 37 128) (.box (-7) 39 128) (.box (-5) 37 128) (.box (-5) 39 128)) (.box (-1) 17 64) (.box (-1) 19 64)),by decide +kernel⟩

private theorem part1n496 : Verified (leaf row1 352000 547000 949850) (-1) 11 32 :=
  ⟨(.box (-1) 11 32),by decide +kernel⟩

private theorem part1n492 : Verified (leaf row1 352000 547000 949850) (-1) 5 16 :=
  branch (-1) 5 16 part1n493 part1n494 part1n495 part1n496

private theorem part1n497 : Verified (leaf row1 352000 547000 949850) (-1) 7 16 :=
  ⟨(.box (-1) 7 16),by decide +kernel⟩

private theorem part1n489 : Verified (leaf row1 352000 547000 949850) (-1) 3 8 :=
  branch (-1) 3 8 part1n490 part1n491 part1n492 part1n497

private theorem part1n221 : Verified (leaf row1 352000 547000 949850) (-1) 1 4 :=
  branch (-1) 1 4 part1n222 part1n227 part1n228 part1n489

private theorem part1n498 : Verified (leaf row1 352000 547000 949850) (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem part1n218 : Verified (leaf row1 352000 547000 949850) (-1) 1 2 :=
  branch (-1) 1 2 part1n219 part1n220 part1n221 part1n498

private theorem part1n500 : Verified (leaf row1 352000 547000 949850) 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem part1n502 : Verified (leaf row1 352000 547000 949850) 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem part1n504 : Verified (leaf row1 352000 547000 949850) 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem part1n506 : Verified (leaf row1 352000 547000 949850) 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem part1n508 : Verified (leaf row1 352000 547000 949850) 1 (-3) 64 :=
  ⟨(.box 1 (-3) 64),by decide +kernel⟩

private theorem part1n510 : Verified (leaf row1 352000 547000 949850) 1 (-3) 128 :=
  ⟨(.box 1 (-3) 128),by decide +kernel⟩

private theorem part1n511 : Verified (leaf row1 352000 547000 949850) 1 (-1) 128 :=
  ⟨(.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.split (.box 1 (-3) 4096) (.box 1 (-1) 4096) (.box 3 (-3) 4096) (.box 3 (-1) 4096)) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)),by decide +kernel⟩

private theorem part1n512 : Verified (leaf row1 352000 547000 949850) 3 (-3) 128 :=
  ⟨(.box 3 (-3) 128),by decide +kernel⟩

private theorem part1n513 : Verified (leaf row1 352000 547000 949850) 3 (-1) 128 :=
  ⟨(.box 3 (-1) 128),by decide +kernel⟩

private theorem part1n509 : Verified (leaf row1 352000 547000 949850) 1 (-1) 64 :=
  branch 1 (-1) 64 part1n510 part1n511 part1n512 part1n513

private theorem part1n514 : Verified (leaf row1 352000 547000 949850) 3 (-3) 64 :=
  ⟨(.box 3 (-3) 64),by decide +kernel⟩

private theorem part1n515 : Verified (leaf row1 352000 547000 949850) 3 (-1) 64 :=
  ⟨(.box 3 (-1) 64),by decide +kernel⟩

private theorem part1n507 : Verified (leaf row1 352000 547000 949850) 1 (-1) 32 :=
  branch 1 (-1) 32 part1n508 part1n509 part1n514 part1n515

private theorem part1n516 : Verified (leaf row1 352000 547000 949850) 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem part1n517 : Verified (leaf row1 352000 547000 949850) 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem part1n505 : Verified (leaf row1 352000 547000 949850) 1 (-1) 16 :=
  branch 1 (-1) 16 part1n506 part1n507 part1n516 part1n517

private theorem part1n518 : Verified (leaf row1 352000 547000 949850) 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem part1n519 : Verified (leaf row1 352000 547000 949850) 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem part1n503 : Verified (leaf row1 352000 547000 949850) 1 (-1) 8 :=
  branch 1 (-1) 8 part1n504 part1n505 part1n518 part1n519

private theorem part1n520 : Verified (leaf row1 352000 547000 949850) 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem part1n521 : Verified (leaf row1 352000 547000 949850) 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem part1n501 : Verified (leaf row1 352000 547000 949850) 1 (-1) 4 :=
  branch 1 (-1) 4 part1n502 part1n503 part1n520 part1n521

private theorem part1n522 : Verified (leaf row1 352000 547000 949850) 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem part1n523 : Verified (leaf row1 352000 547000 949850) 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem part1n499 : Verified (leaf row1 352000 547000 949850) 1 (-1) 2 :=
  branch 1 (-1) 2 part1n500 part1n501 part1n522 part1n523

private theorem part1n534 : Verified (leaf row1 352000 547000 949850) 1 1 2048 :=
  ⟨(.split (.box 1 1 4096) (.box 1 3 4096) (.box 3 1 4096) (.box 3 3 4096)),by decide +kernel⟩

private theorem part1n535 : Verified (leaf row1 352000 547000 949850) 1 3 2048 :=
  ⟨(.split (.split (.box 1 9 8192) (.box 1 11 8192) (.box 3 9 8192) (.box 3 11 8192)) (.split (.box 1 13 8192) (.split (.box 1 29 16384) (.box 1 31 16384) (.box 3 29 16384) (.box 3 31 16384)) (.box 3 13 8192) (.box 3 15 8192)) (.box 3 5 4096) (.box 3 7 4096)),by decide +kernel⟩

private theorem part1n536 : Verified (leaf row1 352000 547000 949850) 3 1 2048 :=
  ⟨(.split (.box 5 1 4096) (.box 5 3 4096) (.box 7 1 4096) (.box 7 3 4096)),by decide +kernel⟩

private theorem part1n538 : Verified (leaf row1 352000 547000 949850) 5 5 4096 :=
  ⟨(.split (.box 9 9 8192) (.box 9 11 8192) (.box 11 9 8192) (.box 11 11 8192)),by decide +kernel⟩

private theorem part1n539 : Verified (leaf row1 352000 547000 949850) 5 7 4096 :=
  ⟨(.split (.box 9 13 8192) (.box 9 15 8192) (.box 11 13 8192) (.box 11 15 8192)),by decide +kernel⟩

private theorem part1n540 : Verified (leaf row1 352000 547000 949850) 7 5 4096 :=
  ⟨(.split (.box 13 9 8192) (.box 13 11 8192) (.box 15 9 8192) (.box 15 11 8192)),by decide +kernel⟩

private theorem part1n542 : Verified (leaf row1 352000 547000 949850) 13 13 8192 :=
  ⟨(.split (.box 25 25 16384) (.box 25 27 16384) (.box 27 25 16384) (.box 27 27 16384)),by decide +kernel⟩

private theorem part1n543 : Verified (leaf row1 352000 547000 949850) 13 15 8192 :=
  ⟨(.split (.box 25 29 16384) (.box 25 31 16384) (.box 27 29 16384) (.split (.box 53 61 32768) (.box 53 63 32768) (.box 55 61 32768) (.box 55 63 32768))),by decide +kernel⟩

private theorem part1n544 : Verified (leaf row1 352000 547000 949850) 15 13 8192 :=
  ⟨(.split (.box 29 25 16384) (.box 29 27 16384) (.box 31 25 16384) (.box 31 27 16384)),by decide +kernel⟩

private theorem part1n546 : Verified (leaf row1 352000 547000 949850) 29 29 16384 :=
  ⟨(.split (.box 57 57 32768) (.box 57 59 32768) (.box 59 57 32768) (.split (.box 117 117 65536) (.box 117 119 65536) (.box 119 117 65536) (.box 119 119 65536))),by decide +kernel⟩

private theorem part1n547 : Verified (leaf row1 352000 547000 949850) 29 31 16384 :=
  ⟨(.split (.box 57 61 32768) (.box 57 63 32768) (.split (.box 117 121 65536) (.box 117 123 65536) (.box 119 121 65536) (.box 119 123 65536)) (.split (.box 117 125 65536) (.box 117 127 65536) (.box 119 125 65536) (.box 119 127 65536))),by decide +kernel⟩

private theorem part1n548 : Verified (leaf row1 352000 547000 949850) 31 29 16384 :=
  ⟨(.split (.box 61 57 32768) (.split (.box 121 117 65536) (.box 121 119 65536) (.box 123 117 65536) (.box 123 119 65536)) (.box 63 57 32768) (.box 63 59 32768)),by decide +kernel⟩

private theorem part1n550 : Verified (leaf row1 352000 547000 949850) 61 61 32768 :=
  ⟨(.split (.box 121 121 65536) (.split (.box 241 245 131072) (.box 241 247 131072) (.box 243 245 131072) (.box 243 247 131072)) (.split (.box 245 241 131072) (.box 245 243 131072) (.box 247 241 131072) (.box 247 243 131072)) (.split (.box 245 245 131072) (.box 245 247 131072) (.box 247 245 131072) (.box 247 247 131072))),by decide +kernel⟩

private theorem part1n551 : Verified (leaf row1 352000 547000 949850) 61 63 32768 :=
  ⟨(.split (.box 121 125 65536) (.box 121 127 65536) (.split (.box 245 249 131072) (.box 245 251 131072) (.box 247 249 131072) (.box 247 251 131072)) (.box 123 127 65536)),by decide +kernel⟩

private theorem part1n552 : Verified (leaf row1 352000 547000 949850) 63 61 32768 :=
  ⟨(.split (.box 125 121 65536) (.split (.box 249 245 131072) (.box 249 247 131072) (.box 251 245 131072) (.box 251 247 131072)) (.box 127 121 65536) (.box 127 123 65536)),by decide +kernel⟩

private theorem part1n553 : Verified (leaf row1 352000 547000 949850) 63 63 32768 :=
  ⟨(.split (.split (.box 249 249 131072) (.box 249 251 131072) (.box 251 249 131072) (.box 251 251 131072)) (.box 125 127 65536) (.box 127 125 65536) (.box 127 127 65536)),by decide +kernel⟩

private theorem part1n549 : Verified (leaf row1 352000 547000 949850) 31 31 16384 :=
  branch 31 31 16384 part1n550 part1n551 part1n552 part1n553

private theorem part1n545 : Verified (leaf row1 352000 547000 949850) 15 15 8192 :=
  branch 15 15 8192 part1n546 part1n547 part1n548 part1n549

private theorem part1n541 : Verified (leaf row1 352000 547000 949850) 7 7 4096 :=
  branch 7 7 4096 part1n542 part1n543 part1n544 part1n545

private theorem part1n537 : Verified (leaf row1 352000 547000 949850) 3 3 2048 :=
  branch 3 3 2048 part1n538 part1n539 part1n540 part1n541

private theorem part1n533 : Verified (leaf row1 352000 547000 949850) 1 1 1024 :=
  branch 1 1 1024 part1n534 part1n535 part1n536 part1n537

private theorem part1n557 : Verified (leaf row1 352000 547000 949850) 1 17 8192 :=
  ⟨(.split (.box 1 33 16384) (.box 1 35 16384) (.box 3 33 16384) (.box 3 35 16384)),by decide +kernel⟩

private theorem part1n558 : Verified (leaf row1 352000 547000 949850) 1 19 8192 :=
  ⟨(.split (.split (.box 1 73 32768) (.box 1 75 32768) (.box 3 73 32768) (.box 3 75 32768)) (.split (.box 1 77 32768) (.box 1 79 32768) (.box 3 77 32768) (.box 3 79 32768)) (.box 3 37 16384) (.box 3 39 16384)),by decide +kernel⟩

private theorem part1n559 : Verified (leaf row1 352000 547000 949850) 3 17 8192 :=
  ⟨(.box 3 17 8192),by decide +kernel⟩

private theorem part1n560 : Verified (leaf row1 352000 547000 949850) 3 19 8192 :=
  ⟨(.box 3 19 8192),by decide +kernel⟩

private theorem part1n556 : Verified (leaf row1 352000 547000 949850) 1 9 4096 :=
  branch 1 9 4096 part1n557 part1n558 part1n559 part1n560

private theorem part1n562 : Verified (leaf row1 352000 547000 949850) 1 21 8192 :=
  ⟨(.split (.split (.box 1 81 32768) (.box 1 83 32768) (.box 3 81 32768) (.box 3 83 32768)) (.box 1 43 16384) (.box 3 41 16384) (.box 3 43 16384)),by decide +kernel⟩

private theorem part1n563 : Verified (leaf row1 352000 547000 949850) 1 23 8192 :=
  ⟨(.split (.box 1 45 16384) (.box 1 47 16384) (.box 3 45 16384) (.box 3 47 16384)),by decide +kernel⟩

private theorem part1n564 : Verified (leaf row1 352000 547000 949850) 3 21 8192 :=
  ⟨(.box 3 21 8192),by decide +kernel⟩

private theorem part1n565 : Verified (leaf row1 352000 547000 949850) 3 23 8192 :=
  ⟨(.split (.box 5 45 16384) (.box 5 47 16384) (.box 7 45 16384) (.box 7 47 16384)),by decide +kernel⟩

private theorem part1n561 : Verified (leaf row1 352000 547000 949850) 1 11 4096 :=
  branch 1 11 4096 part1n562 part1n563 part1n564 part1n565

private theorem part1n566 : Verified (leaf row1 352000 547000 949850) 3 9 4096 :=
  ⟨(.box 3 9 4096),by decide +kernel⟩

private theorem part1n567 : Verified (leaf row1 352000 547000 949850) 3 11 4096 :=
  ⟨(.split (.box 5 21 8192) (.box 5 23 8192) (.box 7 21 8192) (.box 7 23 8192)),by decide +kernel⟩

private theorem part1n555 : Verified (leaf row1 352000 547000 949850) 1 5 2048 :=
  branch 1 5 2048 part1n556 part1n561 part1n566 part1n567

private theorem part1n569 : Verified (leaf row1 352000 547000 949850) 1 13 4096 :=
  ⟨(.split (.split (.box 1 49 16384) (.box 1 51 16384) (.box 3 49 16384) (.box 3 51 16384)) (.box 1 27 8192) (.box 3 25 8192) (.box 3 27 8192)),by decide +kernel⟩

private theorem part1n570 : Verified (leaf row1 352000 547000 949850) 1 15 4096 :=
  ⟨(.split (.box 1 29 8192) (.box 1 31 8192) (.box 3 29 8192) (.box 3 31 8192)),by decide +kernel⟩

private theorem part1n571 : Verified (leaf row1 352000 547000 949850) 3 13 4096 :=
  ⟨(.split (.box 5 25 8192) (.box 5 27 8192) (.box 7 25 8192) (.box 7 27 8192)),by decide +kernel⟩

private theorem part1n572 : Verified (leaf row1 352000 547000 949850) 3 15 4096 :=
  ⟨(.split (.box 5 29 8192) (.box 5 31 8192) (.box 7 29 8192) (.box 7 31 8192)),by decide +kernel⟩

private theorem part1n568 : Verified (leaf row1 352000 547000 949850) 1 7 2048 :=
  branch 1 7 2048 part1n569 part1n570 part1n571 part1n572

private theorem part1n574 : Verified (leaf row1 352000 547000 949850) 5 9 4096 :=
  ⟨(.split (.box 9 17 8192) (.box 9 19 8192) (.box 11 17 8192) (.box 11 19 8192)),by decide +kernel⟩

private theorem part1n575 : Verified (leaf row1 352000 547000 949850) 5 11 4096 :=
  ⟨(.box 5 11 4096),by decide +kernel⟩

private theorem part1n577 : Verified (leaf row1 352000 547000 949850) 13 17 8192 :=
  ⟨(.split (.box 25 33 16384) (.box 25 35 16384) (.box 27 33 16384) (.box 27 35 16384)),by decide +kernel⟩

private theorem part1n578 : Verified (leaf row1 352000 547000 949850) 13 19 8192 :=
  ⟨(.box 13 19 8192),by decide +kernel⟩

private theorem part1n580 : Verified (leaf row1 352000 547000 949850) 29 33 16384 :=
  ⟨(.split (.box 57 65 32768) (.box 57 67 32768) (.box 59 65 32768) (.box 59 67 32768)),by decide +kernel⟩

private theorem part1n581 : Verified (leaf row1 352000 547000 949850) 29 35 16384 :=
  ⟨(.box 29 35 16384),by decide +kernel⟩

private theorem part1n582 : Verified (leaf row1 352000 547000 949850) 31 33 16384 :=
  ⟨(.split (.split (.box 121 129 65536) (.box 121 131 65536) (.box 123 129 65536) (.box 123 131 65536)) (.box 61 67 32768) (.split (.box 125 129 65536) (.box 125 131 65536) (.box 127 129 65536) (.box 127 131 65536)) (.box 63 67 32768)),by decide +kernel⟩

private theorem part1n583 : Verified (leaf row1 352000 547000 949850) 31 35 16384 :=
  ⟨(.box 31 35 16384),by decide +kernel⟩

private theorem part1n579 : Verified (leaf row1 352000 547000 949850) 15 17 8192 :=
  branch 15 17 8192 part1n580 part1n581 part1n582 part1n583

private theorem part1n584 : Verified (leaf row1 352000 547000 949850) 15 19 8192 :=
  ⟨(.split (.box 29 37 16384) (.box 29 39 16384) (.box 31 37 16384) (.box 31 39 16384)),by decide +kernel⟩

private theorem part1n576 : Verified (leaf row1 352000 547000 949850) 7 9 4096 :=
  branch 7 9 4096 part1n577 part1n578 part1n579 part1n584

private theorem part1n585 : Verified (leaf row1 352000 547000 949850) 7 11 4096 :=
  ⟨(.split (.box 13 21 8192) (.box 13 23 8192) (.box 15 21 8192) (.box 15 23 8192)),by decide +kernel⟩

private theorem part1n573 : Verified (leaf row1 352000 547000 949850) 3 5 2048 :=
  branch 3 5 2048 part1n574 part1n575 part1n576 part1n585

private theorem part1n586 : Verified (leaf row1 352000 547000 949850) 3 7 2048 :=
  ⟨(.split (.box 5 13 4096) (.box 5 15 4096) (.box 7 13 4096) (.box 7 15 4096)),by decide +kernel⟩

private theorem part1n554 : Verified (leaf row1 352000 547000 949850) 1 3 1024 :=
  branch 1 3 1024 part1n555 part1n568 part1n573 part1n586

private theorem part1n588 : Verified (leaf row1 352000 547000 949850) 5 1 2048 :=
  ⟨(.box 5 1 2048),by decide +kernel⟩

private theorem part1n589 : Verified (leaf row1 352000 547000 949850) 5 3 2048 :=
  ⟨(.split (.box 9 5 4096) (.split (.box 17 13 8192) (.split (.box 33 29 16384) (.split (.box 65 61 32768) (.split (.box 129 125 65536) (.box 129 127 65536) (.box 131 125 65536) (.box 131 127 65536)) (.box 67 61 32768) (.box 67 63 32768)) (.box 35 29 16384) (.box 35 31 16384)) (.box 19 13 8192) (.box 19 15 8192)) (.box 11 5 4096) (.box 11 7 4096)),by decide +kernel⟩

private theorem part1n590 : Verified (leaf row1 352000 547000 949850) 7 1 2048 :=
  ⟨(.box 7 1 2048),by decide +kernel⟩

private theorem part1n591 : Verified (leaf row1 352000 547000 949850) 7 3 2048 :=
  ⟨(.box 7 3 2048),by decide +kernel⟩

private theorem part1n587 : Verified (leaf row1 352000 547000 949850) 3 1 1024 :=
  branch 3 1 1024 part1n588 part1n589 part1n590 part1n591

private theorem part1n594 : Verified (leaf row1 352000 547000 949850) 9 9 4096 :=
  ⟨(.split (.split (.split (.box 65 65 32768) (.box 65 67 32768) (.box 67 65 32768) (.box 67 67 32768)) (.box 33 35 16384) (.box 35 33 16384) (.box 35 35 16384)) (.split (.box 33 37 16384) (.box 33 39 16384) (.box 35 37 16384) (.box 35 39 16384)) (.split (.box 37 33 16384) (.box 37 35 16384) (.box 39 33 16384) (.box 39 35 16384)) (.box 19 19 8192)),by decide +kernel⟩

private theorem part1n595 : Verified (leaf row1 352000 547000 949850) 9 11 4096 :=
  ⟨(.split (.box 17 21 8192) (.box 17 23 8192) (.box 19 21 8192) (.box 19 23 8192)),by decide +kernel⟩

private theorem part1n596 : Verified (leaf row1 352000 547000 949850) 11 9 4096 :=
  ⟨(.split (.box 21 17 8192) (.box 21 19 8192) (.box 23 17 8192) (.box 23 19 8192)),by decide +kernel⟩

private theorem part1n597 : Verified (leaf row1 352000 547000 949850) 11 11 4096 :=
  ⟨(.split (.box 21 21 8192) (.box 21 23 8192) (.box 23 21 8192) (.box 23 23 8192)),by decide +kernel⟩

private theorem part1n593 : Verified (leaf row1 352000 547000 949850) 5 5 2048 :=
  branch 5 5 2048 part1n594 part1n595 part1n596 part1n597

private theorem part1n598 : Verified (leaf row1 352000 547000 949850) 5 7 2048 :=
  ⟨(.split (.box 9 13 4096) (.box 9 15 4096) (.box 11 13 4096) (.box 11 15 4096)),by decide +kernel⟩

private theorem part1n599 : Verified (leaf row1 352000 547000 949850) 7 5 2048 :=
  ⟨(.split (.box 13 9 4096) (.box 13 11 4096) (.box 15 9 4096) (.box 15 11 4096)),by decide +kernel⟩

private theorem part1n600 : Verified (leaf row1 352000 547000 949850) 7 7 2048 :=
  ⟨(.split (.box 13 13 4096) (.box 13 15 4096) (.box 15 13 4096) (.box 15 15 4096)),by decide +kernel⟩

private theorem part1n592 : Verified (leaf row1 352000 547000 949850) 3 3 1024 :=
  branch 3 3 1024 part1n593 part1n598 part1n599 part1n600

private theorem part1n532 : Verified (leaf row1 352000 547000 949850) 1 1 512 :=
  branch 1 1 512 part1n533 part1n554 part1n587 part1n592

private theorem part1n603 : Verified (leaf row1 352000 547000 949850) 1 9 2048 :=
  ⟨(.split (.split (.box 1 33 8192) (.box 1 35 8192) (.box 3 33 8192) (.box 3 35 8192)) (.box 1 19 4096) (.box 3 17 4096) (.box 3 19 4096)),by decide +kernel⟩

private theorem part1n604 : Verified (leaf row1 352000 547000 949850) 1 11 2048 :=
  ⟨(.split (.box 1 21 4096) (.box 1 23 4096) (.box 3 21 4096) (.box 3 23 4096)),by decide +kernel⟩

private theorem part1n605 : Verified (leaf row1 352000 547000 949850) 3 9 2048 :=
  ⟨(.split (.box 5 17 4096) (.box 5 19 4096) (.box 7 17 4096) (.box 7 19 4096)),by decide +kernel⟩

private theorem part1n606 : Verified (leaf row1 352000 547000 949850) 3 11 2048 :=
  ⟨(.split (.box 5 21 4096) (.box 5 23 4096) (.box 7 21 4096) (.box 7 23 4096)),by decide +kernel⟩

private theorem part1n602 : Verified (leaf row1 352000 547000 949850) 1 5 1024 :=
  branch 1 5 1024 part1n603 part1n604 part1n605 part1n606

private theorem part1n607 : Verified (leaf row1 352000 547000 949850) 1 7 1024 :=
  ⟨(.split (.box 1 13 2048) (.box 1 15 2048) (.split (.box 5 25 4096) (.box 5 27 4096) (.box 7 25 4096) (.box 7 27 4096)) (.box 3 15 2048)),by decide +kernel⟩

private theorem part1n608 : Verified (leaf row1 352000 547000 949850) 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem part1n609 : Verified (leaf row1 352000 547000 949850) 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem part1n601 : Verified (leaf row1 352000 547000 949850) 1 3 512 :=
  branch 1 3 512 part1n602 part1n607 part1n608 part1n609

private theorem part1n610 : Verified (leaf row1 352000 547000 949850) 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.split (.box 9 5 2048) (.box 9 7 2048) (.box 11 5 2048) (.box 11 7 2048)) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem part1n611 : Verified (leaf row1 352000 547000 949850) 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.split (.box 13 9 2048) (.box 13 11 2048) (.box 15 9 2048) (.box 15 11 2048)) (.box 7 7 1024)),by decide +kernel⟩

private theorem part1n531 : Verified (leaf row1 352000 547000 949850) 1 1 256 :=
  branch 1 1 256 part1n532 part1n601 part1n610 part1n611

private theorem part1n614 : Verified (leaf row1 352000 547000 949850) 1 9 1024 :=
  ⟨(.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)),by decide +kernel⟩

private theorem part1n615 : Verified (leaf row1 352000 547000 949850) 1 11 1024 :=
  ⟨(.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)),by decide +kernel⟩

private theorem part1n616 : Verified (leaf row1 352000 547000 949850) 3 9 1024 :=
  ⟨(.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)),by decide +kernel⟩

private theorem part1n617 : Verified (leaf row1 352000 547000 949850) 3 11 1024 :=
  ⟨(.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048)),by decide +kernel⟩

private theorem part1n613 : Verified (leaf row1 352000 547000 949850) 1 5 512 :=
  branch 1 5 512 part1n614 part1n615 part1n616 part1n617

private theorem part1n618 : Verified (leaf row1 352000 547000 949850) 1 7 512 :=
  ⟨(.split (.box 1 13 1024) (.box 1 15 1024) (.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)) (.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048))),by decide +kernel⟩

private theorem part1n619 : Verified (leaf row1 352000 547000 949850) 3 5 512 :=
  ⟨(.split (.box 5 9 1024) (.box 5 11 1024) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem part1n620 : Verified (leaf row1 352000 547000 949850) 3 7 512 :=
  ⟨(.split (.box 5 13 1024) (.box 5 15 1024) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem part1n612 : Verified (leaf row1 352000 547000 949850) 1 3 256 :=
  branch 1 3 256 part1n613 part1n618 part1n619 part1n620

private theorem part1n621 : Verified (leaf row1 352000 547000 949850) 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem part1n622 : Verified (leaf row1 352000 547000 949850) 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.split (.box 13 9 1024) (.box 13 11 1024) (.box 15 9 1024) (.box 15 11 1024)) (.box 7 7 512)),by decide +kernel⟩

private theorem part1n530 : Verified (leaf row1 352000 547000 949850) 1 1 128 :=
  branch 1 1 128 part1n531 part1n612 part1n621 part1n622

private theorem part1n625 : Verified (leaf row1 352000 547000 949850) 1 9 512 :=
  ⟨(.split (.box 1 17 1024) (.box 1 19 1024) (.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)) (.split (.box 5 37 2048) (.box 5 39 2048) (.box 7 37 2048) (.box 7 39 2048))),by decide +kernel⟩

private theorem part1n626 : Verified (leaf row1 352000 547000 949850) 1 11 512 :=
  ⟨(.split (.box 1 21 1024) (.box 1 23 1024) (.split (.box 5 41 2048) (.box 5 43 2048) (.box 7 41 2048) (.box 7 43 2048)) (.split (.box 5 45 2048) (.box 5 47 2048) (.box 7 45 2048) (.box 7 47 2048))),by decide +kernel⟩

private theorem part1n627 : Verified (leaf row1 352000 547000 949850) 3 9 512 :=
  ⟨(.split (.box 5 17 1024) (.box 5 19 1024) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem part1n628 : Verified (leaf row1 352000 547000 949850) 3 11 512 :=
  ⟨(.split (.box 5 21 1024) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem part1n624 : Verified (leaf row1 352000 547000 949850) 1 5 256 :=
  branch 1 5 256 part1n625 part1n626 part1n627 part1n628

private theorem part1n630 : Verified (leaf row1 352000 547000 949850) 1 13 512 :=
  ⟨(.split (.box 1 25 1024) (.box 1 27 1024) (.split (.box 5 49 2048) (.box 5 51 2048) (.box 7 49 2048) (.box 7 51 2048)) (.split (.box 5 53 2048) (.box 5 55 2048) (.box 7 53 2048) (.box 7 55 2048))),by decide +kernel⟩

private theorem part1n631 : Verified (leaf row1 352000 547000 949850) 1 15 512 :=
  ⟨(.split (.box 1 29 1024) (.box 1 31 1024) (.split (.box 5 57 2048) (.box 5 59 2048) (.box 7 57 2048) (.box 7 59 2048)) (.split (.box 5 61 2048) (.box 5 63 2048) (.box 7 61 2048) (.box 7 63 2048))),by decide +kernel⟩

private theorem part1n632 : Verified (leaf row1 352000 547000 949850) 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem part1n633 : Verified (leaf row1 352000 547000 949850) 3 15 512 :=
  ⟨(.split (.box 5 29 1024) (.box 5 31 1024) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem part1n629 : Verified (leaf row1 352000 547000 949850) 1 7 256 :=
  branch 1 7 256 part1n630 part1n631 part1n632 part1n633

private theorem part1n634 : Verified (leaf row1 352000 547000 949850) 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem part1n635 : Verified (leaf row1 352000 547000 949850) 3 7 256 :=
  ⟨(.box 3 7 256),by decide +kernel⟩

private theorem part1n623 : Verified (leaf row1 352000 547000 949850) 1 3 128 :=
  branch 1 3 128 part1n624 part1n629 part1n634 part1n635

private theorem part1n636 : Verified (leaf row1 352000 547000 949850) 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.split (.box 9 5 512) (.box 9 7 512) (.box 11 5 512) (.box 11 7 512)) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem part1n637 : Verified (leaf row1 352000 547000 949850) 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem part1n529 : Verified (leaf row1 352000 547000 949850) 1 1 64 :=
  branch 1 1 64 part1n530 part1n623 part1n636 part1n637

private theorem part1n641 : Verified (leaf row1 352000 547000 949850) 1 17 512 :=
  ⟨(.split (.box 1 33 1024) (.box 1 35 1024) (.split (.box 5 65 2048) (.box 5 67 2048) (.box 7 65 2048) (.box 7 67 2048)) (.split (.box 5 69 2048) (.box 5 71 2048) (.box 7 69 2048) (.box 7 71 2048))),by decide +kernel⟩

private theorem part1n642 : Verified (leaf row1 352000 547000 949850) 1 19 512 :=
  ⟨(.split (.box 1 37 1024) (.box 1 39 1024) (.box 3 37 1024) (.box 3 39 1024)),by decide +kernel⟩

private theorem part1n643 : Verified (leaf row1 352000 547000 949850) 3 17 512 :=
  ⟨(.split (.box 5 33 1024) (.box 5 35 1024) (.box 7 33 1024) (.box 7 35 1024)),by decide +kernel⟩

private theorem part1n644 : Verified (leaf row1 352000 547000 949850) 3 19 512 :=
  ⟨(.split (.box 5 37 1024) (.box 5 39 1024) (.box 7 37 1024) (.box 7 39 1024)),by decide +kernel⟩

private theorem part1n640 : Verified (leaf row1 352000 547000 949850) 1 9 256 :=
  branch 1 9 256 part1n641 part1n642 part1n643 part1n644

private theorem part1n645 : Verified (leaf row1 352000 547000 949850) 1 11 256 :=
  ⟨(.split (.split (.box 1 41 1024) (.box 1 43 1024) (.box 3 41 1024) (.box 3 43 1024)) (.split (.box 1 45 1024) (.box 1 47 1024) (.box 3 45 1024) (.box 3 47 1024)) (.box 3 21 512) (.box 3 23 512)),by decide +kernel⟩

private theorem part1n646 : Verified (leaf row1 352000 547000 949850) 3 9 256 :=
  ⟨(.box 3 9 256),by decide +kernel⟩

private theorem part1n647 : Verified (leaf row1 352000 547000 949850) 3 11 256 :=
  ⟨(.box 3 11 256),by decide +kernel⟩

private theorem part1n639 : Verified (leaf row1 352000 547000 949850) 1 5 128 :=
  branch 1 5 128 part1n640 part1n645 part1n646 part1n647

private theorem part1n649 : Verified (leaf row1 352000 547000 949850) 1 13 256 :=
  ⟨(.split (.split (.box 1 49 1024) (.box 1 51 1024) (.box 3 49 1024) (.box 3 51 1024)) (.split (.box 1 53 1024) (.box 1 55 1024) (.box 3 53 1024) (.box 3 55 1024)) (.box 3 25 512) (.box 3 27 512)),by decide +kernel⟩

private theorem part1n650 : Verified (leaf row1 352000 547000 949850) 1 15 256 :=
  ⟨(.split (.split (.box 1 57 1024) (.box 1 59 1024) (.box 3 57 1024) (.box 3 59 1024)) (.box 1 31 512) (.box 3 29 512) (.box 3 31 512)),by decide +kernel⟩

private theorem part1n651 : Verified (leaf row1 352000 547000 949850) 3 13 256 :=
  ⟨(.box 3 13 256),by decide +kernel⟩

private theorem part1n652 : Verified (leaf row1 352000 547000 949850) 3 15 256 :=
  ⟨(.box 3 15 256),by decide +kernel⟩

private theorem part1n648 : Verified (leaf row1 352000 547000 949850) 1 7 128 :=
  branch 1 7 128 part1n649 part1n650 part1n651 part1n652

private theorem part1n653 : Verified (leaf row1 352000 547000 949850) 3 5 128 :=
  ⟨(.box 3 5 128),by decide +kernel⟩

private theorem part1n654 : Verified (leaf row1 352000 547000 949850) 3 7 128 :=
  ⟨(.box 3 7 128),by decide +kernel⟩

private theorem part1n638 : Verified (leaf row1 352000 547000 949850) 1 3 64 :=
  branch 1 3 64 part1n639 part1n648 part1n653 part1n654

private theorem part1n655 : Verified (leaf row1 352000 547000 949850) 3 1 64 :=
  ⟨(.split (.box 5 1 128) (.box 5 3 128) (.box 7 1 128) (.box 7 3 128)),by decide +kernel⟩

private theorem part1n656 : Verified (leaf row1 352000 547000 949850) 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem part1n528 : Verified (leaf row1 352000 547000 949850) 1 1 32 :=
  branch 1 1 32 part1n529 part1n638 part1n655 part1n656

private theorem part1n657 : Verified (leaf row1 352000 547000 949850) 1 3 32 :=
  ⟨(.split (.split (.split (.split (.box 1 33 512) (.box 1 35 512) (.box 3 33 512) (.box 3 35 512)) (.box 1 19 256) (.box 3 17 256) (.box 3 19 256)) (.box 1 11 128) (.box 3 9 128) (.box 3 11 128)) (.box 1 7 64) (.box 3 5 64) (.box 3 7 64)),by decide +kernel⟩

private theorem part1n658 : Verified (leaf row1 352000 547000 949850) 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem part1n659 : Verified (leaf row1 352000 547000 949850) 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem part1n527 : Verified (leaf row1 352000 547000 949850) 1 1 16 :=
  branch 1 1 16 part1n528 part1n657 part1n658 part1n659

private theorem part1n660 : Verified (leaf row1 352000 547000 949850) 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem part1n661 : Verified (leaf row1 352000 547000 949850) 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem part1n662 : Verified (leaf row1 352000 547000 949850) 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem part1n526 : Verified (leaf row1 352000 547000 949850) 1 1 8 :=
  branch 1 1 8 part1n527 part1n660 part1n661 part1n662

private theorem part1n663 : Verified (leaf row1 352000 547000 949850) 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem part1n664 : Verified (leaf row1 352000 547000 949850) 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem part1n665 : Verified (leaf row1 352000 547000 949850) 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem part1n525 : Verified (leaf row1 352000 547000 949850) 1 1 4 :=
  branch 1 1 4 part1n526 part1n663 part1n664 part1n665

private theorem part1n666 : Verified (leaf row1 352000 547000 949850) 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem part1n667 : Verified (leaf row1 352000 547000 949850) 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem part1n668 : Verified (leaf row1 352000 547000 949850) 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem part1n524 : Verified (leaf row1 352000 547000 949850) 1 1 2 :=
  branch 1 1 2 part1n525 part1n666 part1n667 part1n668

private theorem part1n0 : Verified (leaf row1 352000 547000 949850) 0 0 1 :=
  branch 0 0 1 part1n1 part1n218 part1n499 part1n524

theorem checked1 : Verified (leaf row1 352000 547000 949850) 0 0 1 := part1n0

end Page.Twin
