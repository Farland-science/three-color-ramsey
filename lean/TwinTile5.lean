module

public import TwinCheck

@[expose] public section

open Page.Box
namespace Page.Twin

private theorem part5n2 : Verified (leaf row5 295000 480000 889000) (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem part5n3 : Verified (leaf row5 295000 480000 889000) (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem part5n4 : Verified (leaf row5 295000 480000 889000) (-1) (-3) 4 :=
  ⟨(.box (-1) (-3) 4),by decide +kernel⟩

private theorem part5n6 : Verified (leaf row5 295000 480000 889000) (-3) (-3) 8 :=
  ⟨(.box (-3) (-3) 8),by decide +kernel⟩

private theorem part5n8 : Verified (leaf row5 295000 480000 889000) (-7) (-3) 16 :=
  ⟨(.box (-7) (-3) 16),by decide +kernel⟩

private theorem part5n9 : Verified (leaf row5 295000 480000 889000) (-7) (-1) 16 :=
  ⟨(.box (-7) (-1) 16),by decide +kernel⟩

private theorem part5n10 : Verified (leaf row5 295000 480000 889000) (-5) (-3) 16 :=
  ⟨(.box (-5) (-3) 16),by decide +kernel⟩

private theorem part5n12 : Verified (leaf row5 295000 480000 889000) (-11) (-3) 32 :=
  ⟨(.box (-11) (-3) 32),by decide +kernel⟩

private theorem part5n13 : Verified (leaf row5 295000 480000 889000) (-11) (-1) 32 :=
  ⟨(.split (.box (-23) (-3) 64) (.box (-23) (-1) 64) (.box (-21) (-3) 64) (.box (-21) (-1) 64)),by decide +kernel⟩

private theorem part5n14 : Verified (leaf row5 295000 480000 889000) (-9) (-3) 32 :=
  ⟨(.split (.box (-19) (-7) 64) (.box (-19) (-5) 64) (.box (-17) (-7) 64) (.box (-17) (-5) 64)),by decide +kernel⟩

private theorem part5n15 : Verified (leaf row5 295000 480000 889000) (-9) (-1) 32 :=
  ⟨(.split (.box (-19) (-3) 64) (.split (.box (-39) (-3) 128) (.box (-39) (-1) 128) (.box (-37) (-3) 128) (.box (-37) (-1) 128)) (.split (.box (-35) (-7) 128) (.box (-35) (-5) 128) (.box (-33) (-7) 128) (.box (-33) (-5) 128)) (.split (.box (-35) (-3) 128) (.box (-35) (-1) 128) (.box (-33) (-3) 128) (.box (-33) (-1) 128))),by decide +kernel⟩

private theorem part5n11 : Verified (leaf row5 295000 480000 889000) (-5) (-1) 16 :=
  branch (-5) (-1) 16 part5n12 part5n13 part5n14 part5n15

private theorem part5n7 : Verified (leaf row5 295000 480000 889000) (-3) (-1) 8 :=
  branch (-3) (-1) 8 part5n8 part5n9 part5n10 part5n11

private theorem part5n16 : Verified (leaf row5 295000 480000 889000) (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.box (-3) (-5) 16) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem part5n18 : Verified (leaf row5 295000 480000 889000) (-3) (-3) 16 :=
  ⟨(.split (.box (-7) (-7) 32) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.split (.box (-19) (-19) 128) (.box (-19) (-17) 128) (.box (-17) (-19) 128) (.box (-17) (-17) 128)))),by decide +kernel⟩

private theorem part5n20 : Verified (leaf row5 295000 480000 889000) (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.box (-15) (-5) 64) (.box (-13) (-7) 64) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem part5n22 : Verified (leaf row5 295000 480000 889000) (-15) (-3) 64 :=
  ⟨(.split (.box (-31) (-7) 128) (.box (-31) (-5) 128) (.box (-29) (-7) 128) (.box (-29) (-5) 128)),by decide +kernel⟩

private theorem part5n23 : Verified (leaf row5 295000 480000 889000) (-15) (-1) 64 :=
  ⟨(.split (.box (-31) (-3) 128) (.box (-31) (-1) 128) (.box (-29) (-3) 128) (.box (-29) (-1) 128)),by decide +kernel⟩

private theorem part5n24 : Verified (leaf row5 295000 480000 889000) (-13) (-3) 64 :=
  ⟨(.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)),by decide +kernel⟩

private theorem part5n25 : Verified (leaf row5 295000 480000 889000) (-13) (-1) 64 :=
  ⟨(.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128)),by decide +kernel⟩

private theorem part5n21 : Verified (leaf row5 295000 480000 889000) (-7) (-1) 32 :=
  branch (-7) (-1) 32 part5n22 part5n23 part5n24 part5n25

private theorem part5n27 : Verified (leaf row5 295000 480000 889000) (-11) (-7) 64 :=
  ⟨(.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)),by decide +kernel⟩

private theorem part5n28 : Verified (leaf row5 295000 480000 889000) (-11) (-5) 64 :=
  ⟨(.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)),by decide +kernel⟩

private theorem part5n29 : Verified (leaf row5 295000 480000 889000) (-9) (-7) 64 :=
  ⟨(.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)),by decide +kernel⟩

private theorem part5n30 : Verified (leaf row5 295000 480000 889000) (-9) (-5) 64 :=
  ⟨(.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128)),by decide +kernel⟩

private theorem part5n26 : Verified (leaf row5 295000 480000 889000) (-5) (-3) 32 :=
  branch (-5) (-3) 32 part5n27 part5n28 part5n29 part5n30

private theorem part5n32 : Verified (leaf row5 295000 480000 889000) (-11) (-3) 64 :=
  ⟨(.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)),by decide +kernel⟩

private theorem part5n33 : Verified (leaf row5 295000 480000 889000) (-11) (-1) 64 :=
  ⟨(.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem part5n34 : Verified (leaf row5 295000 480000 889000) (-9) (-3) 64 :=
  ⟨(.split (.box (-19) (-7) 128) (.box (-19) (-5) 128) (.box (-17) (-7) 128) (.box (-17) (-5) 128)),by decide +kernel⟩

private theorem part5n35 : Verified (leaf row5 295000 480000 889000) (-9) (-1) 64 :=
  ⟨(.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.box (-17) (-3) 128) (.box (-17) (-1) 128)),by decide +kernel⟩

private theorem part5n31 : Verified (leaf row5 295000 480000 889000) (-5) (-1) 32 :=
  branch (-5) (-1) 32 part5n32 part5n33 part5n34 part5n35

private theorem part5n19 : Verified (leaf row5 295000 480000 889000) (-3) (-1) 16 :=
  branch (-3) (-1) 16 part5n20 part5n21 part5n26 part5n31

private theorem part5n36 : Verified (leaf row5 295000 480000 889000) (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem part5n38 : Verified (leaf row5 295000 480000 889000) (-3) (-3) 32 :=
  ⟨(.split (.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)) (.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)) (.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)) (.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.box (-9) (-9) 128))),by decide +kernel⟩

private theorem part5n40 : Verified (leaf row5 295000 480000 889000) (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.box (-15) (-5) 128) (.box (-13) (-7) 128) (.box (-13) (-5) 128)),by decide +kernel⟩

private theorem part5n41 : Verified (leaf row5 295000 480000 889000) (-7) (-1) 64 :=
  ⟨(.split (.box (-15) (-3) 128) (.box (-15) (-1) 128) (.box (-13) (-3) 128) (.box (-13) (-1) 128)),by decide +kernel⟩

private theorem part5n42 : Verified (leaf row5 295000 480000 889000) (-5) (-3) 64 :=
  ⟨(.split (.box (-11) (-7) 128) (.box (-11) (-5) 128) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem part5n44 : Verified (leaf row5 295000 480000 889000) (-11) (-3) 128 :=
  ⟨(.split (.box (-23) (-7) 256) (.box (-23) (-5) 256) (.box (-21) (-7) 256) (.box (-21) (-5) 256)),by decide +kernel⟩

private theorem part5n45 : Verified (leaf row5 295000 480000 889000) (-11) (-1) 128 :=
  ⟨(.split (.box (-23) (-3) 256) (.box (-23) (-1) 256) (.box (-21) (-3) 256) (.box (-21) (-1) 256)),by decide +kernel⟩

private theorem part5n46 : Verified (leaf row5 295000 480000 889000) (-9) (-3) 128 :=
  ⟨(.split (.box (-19) (-7) 256) (.box (-19) (-5) 256) (.box (-17) (-7) 256) (.box (-17) (-5) 256)),by decide +kernel⟩

private theorem part5n47 : Verified (leaf row5 295000 480000 889000) (-9) (-1) 128 :=
  ⟨(.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.box (-17) (-3) 256) (.box (-17) (-1) 256)),by decide +kernel⟩

private theorem part5n43 : Verified (leaf row5 295000 480000 889000) (-5) (-1) 64 :=
  branch (-5) (-1) 64 part5n44 part5n45 part5n46 part5n47

private theorem part5n39 : Verified (leaf row5 295000 480000 889000) (-3) (-1) 32 :=
  branch (-3) (-1) 32 part5n40 part5n41 part5n42 part5n43

private theorem part5n48 : Verified (leaf row5 295000 480000 889000) (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem part5n50 : Verified (leaf row5 295000 480000 889000) (-3) (-3) 64 :=
  ⟨(.split (.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)) (.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)) (.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)) (.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.box (-9) (-9) 256))),by decide +kernel⟩

private theorem part5n52 : Verified (leaf row5 295000 480000 889000) (-7) (-3) 128 :=
  ⟨(.split (.box (-15) (-7) 256) (.box (-15) (-5) 256) (.box (-13) (-7) 256) (.box (-13) (-5) 256)),by decide +kernel⟩

private theorem part5n53 : Verified (leaf row5 295000 480000 889000) (-7) (-1) 128 :=
  ⟨(.split (.box (-15) (-3) 256) (.box (-15) (-1) 256) (.box (-13) (-3) 256) (.box (-13) (-1) 256)),by decide +kernel⟩

private theorem part5n54 : Verified (leaf row5 295000 480000 889000) (-5) (-3) 128 :=
  ⟨(.split (.box (-11) (-7) 256) (.box (-11) (-5) 256) (.box (-9) (-7) 256) (.box (-9) (-5) 256)),by decide +kernel⟩

private theorem part5n55 : Verified (leaf row5 295000 480000 889000) (-5) (-1) 128 :=
  ⟨(.split (.box (-11) (-3) 256) (.box (-11) (-1) 256) (.box (-9) (-3) 256) (.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512))),by decide +kernel⟩

private theorem part5n51 : Verified (leaf row5 295000 480000 889000) (-3) (-1) 64 :=
  branch (-3) (-1) 64 part5n52 part5n53 part5n54 part5n55

private theorem part5n56 : Verified (leaf row5 295000 480000 889000) (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.box (-7) (-9) 256) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem part5n58 : Verified (leaf row5 295000 480000 889000) (-3) (-3) 128 :=
  ⟨(.split (.box (-7) (-7) 256) (.box (-7) (-5) 256) (.box (-5) (-7) 256) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem part5n60 : Verified (leaf row5 295000 480000 889000) (-7) (-3) 256 :=
  ⟨(.split (.box (-15) (-7) 512) (.box (-15) (-5) 512) (.box (-13) (-7) 512) (.box (-13) (-5) 512)),by decide +kernel⟩

private theorem part5n61 : Verified (leaf row5 295000 480000 889000) (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.box (-13) (-3) 512) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem part5n62 : Verified (leaf row5 295000 480000 889000) (-5) (-3) 256 :=
  ⟨(.split (.box (-11) (-7) 512) (.box (-11) (-5) 512) (.box (-9) (-7) 512) (.box (-9) (-5) 512)),by decide +kernel⟩

private theorem part5n63 : Verified (leaf row5 295000 480000 889000) (-5) (-1) 256 :=
  ⟨(.split (.box (-11) (-3) 512) (.box (-11) (-1) 512) (.box (-9) (-3) 512) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem part5n59 : Verified (leaf row5 295000 480000 889000) (-3) (-1) 128 :=
  branch (-3) (-1) 128 part5n60 part5n61 part5n62 part5n63

private theorem part5n64 : Verified (leaf row5 295000 480000 889000) (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.box (-7) (-9) 512) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem part5n66 : Verified (leaf row5 295000 480000 889000) (-3) (-3) 256 :=
  ⟨(.split (.box (-7) (-7) 512) (.box (-7) (-5) 512) (.box (-5) (-7) 512) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem part5n68 : Verified (leaf row5 295000 480000 889000) (-7) (-3) 512 :=
  ⟨(.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)),by decide +kernel⟩

private theorem part5n69 : Verified (leaf row5 295000 480000 889000) (-7) (-1) 512 :=
  ⟨(.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)),by decide +kernel⟩

private theorem part5n70 : Verified (leaf row5 295000 480000 889000) (-5) (-3) 512 :=
  ⟨(.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)),by decide +kernel⟩

private theorem part5n71 : Verified (leaf row5 295000 480000 889000) (-5) (-1) 512 :=
  ⟨(.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024)),by decide +kernel⟩

private theorem part5n67 : Verified (leaf row5 295000 480000 889000) (-3) (-1) 256 :=
  branch (-3) (-1) 256 part5n68 part5n69 part5n70 part5n71

private theorem part5n72 : Verified (leaf row5 295000 480000 889000) (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem part5n74 : Verified (leaf row5 295000 480000 889000) (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem part5n75 : Verified (leaf row5 295000 480000 889000) (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.box (-9) (-5) 2048)) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.box (-9) (-3) 2048) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem part5n76 : Verified (leaf row5 295000 480000 889000) (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem part5n79 : Verified (leaf row5 295000 480000 889000) (-7) (-7) 2048 :=
  ⟨(.split (.box (-15) (-15) 4096) (.box (-15) (-13) 4096) (.box (-13) (-15) 4096) (.box (-13) (-13) 4096)),by decide +kernel⟩

private theorem part5n80 : Verified (leaf row5 295000 480000 889000) (-7) (-5) 2048 :=
  ⟨(.split (.box (-15) (-11) 4096) (.box (-15) (-9) 4096) (.box (-13) (-11) 4096) (.box (-13) (-9) 4096)),by decide +kernel⟩

private theorem part5n81 : Verified (leaf row5 295000 480000 889000) (-5) (-7) 2048 :=
  ⟨(.split (.box (-11) (-15) 4096) (.box (-11) (-13) 4096) (.box (-9) (-15) 4096) (.box (-9) (-13) 4096)),by decide +kernel⟩

private theorem part5n82 : Verified (leaf row5 295000 480000 889000) (-5) (-5) 2048 :=
  ⟨(.split (.box (-11) (-11) 4096) (.split (.box (-23) (-19) 8192) (.box (-23) (-17) 8192) (.box (-21) (-19) 8192) (.box (-21) (-17) 8192)) (.box (-9) (-11) 4096) (.split (.box (-19) (-19) 8192) (.box (-19) (-17) 8192) (.box (-17) (-19) 8192) (.box (-17) (-17) 8192))),by decide +kernel⟩

private theorem part5n78 : Verified (leaf row5 295000 480000 889000) (-3) (-3) 1024 :=
  branch (-3) (-3) 1024 part5n79 part5n80 part5n81 part5n82

private theorem part5n84 : Verified (leaf row5 295000 480000 889000) (-7) (-3) 2048 :=
  ⟨(.split (.box (-15) (-7) 4096) (.box (-15) (-5) 4096) (.split (.box (-27) (-15) 8192) (.box (-27) (-13) 8192) (.box (-25) (-15) 8192) (.box (-25) (-13) 8192)) (.box (-13) (-5) 4096)),by decide +kernel⟩

private theorem part5n85 : Verified (leaf row5 295000 480000 889000) (-7) (-1) 2048 :=
  ⟨(.split (.box (-15) (-3) 4096) (.box (-15) (-1) 4096) (.box (-13) (-3) 4096) (.box (-13) (-1) 4096)),by decide +kernel⟩

private theorem part5n87 : Verified (leaf row5 295000 480000 889000) (-11) (-7) 4096 :=
  ⟨(.split (.box (-23) (-15) 8192) (.box (-23) (-13) 8192) (.box (-21) (-15) 8192) (.split (.box (-43) (-27) 16384) (.box (-43) (-25) 16384) (.box (-41) (-27) 16384) (.box (-41) (-25) 16384))),by decide +kernel⟩

private theorem part5n88 : Verified (leaf row5 295000 480000 889000) (-11) (-5) 4096 :=
  ⟨(.split (.box (-23) (-11) 8192) (.box (-23) (-9) 8192) (.split (.box (-43) (-23) 16384) (.box (-43) (-21) 16384) (.box (-41) (-23) 16384) (.box (-41) (-21) 16384)) (.split (.box (-43) (-19) 16384) (.box (-43) (-17) 16384) (.box (-41) (-19) 16384) (.box (-41) (-17) 16384))),by decide +kernel⟩

private theorem part5n89 : Verified (leaf row5 295000 480000 889000) (-9) (-7) 4096 :=
  ⟨(.split (.split (.box (-39) (-31) 16384) (.box (-39) (-29) 16384) (.box (-37) (-31) 16384) (.box (-37) (-29) 16384)) (.split (.box (-39) (-27) 16384) (.box (-39) (-25) 16384) (.box (-37) (-27) 16384) (.box (-37) (-25) 16384)) (.box (-17) (-15) 8192) (.split (.box (-35) (-27) 16384) (.box (-35) (-25) 16384) (.box (-33) (-27) 16384) (.box (-33) (-25) 16384))),by decide +kernel⟩

private theorem part5n91 : Verified (leaf row5 295000 480000 889000) (-19) (-11) 8192 :=
  ⟨(.split (.box (-39) (-23) 16384) (.split (.box (-79) (-43) 32768) (.box (-79) (-41) 32768) (.box (-77) (-43) 32768) (.box (-77) (-41) 32768)) (.split (.box (-75) (-47) 32768) (.box (-75) (-45) 32768) (.box (-73) (-47) 32768) (.box (-73) (-45) 32768)) (.split (.box (-75) (-43) 32768) (.box (-75) (-41) 32768) (.box (-73) (-43) 32768) (.box (-73) (-41) 32768))),by decide +kernel⟩

private theorem part5n92 : Verified (leaf row5 295000 480000 889000) (-19) (-9) 8192 :=
  ⟨(.split (.box (-39) (-19) 16384) (.box (-39) (-17) 16384) (.split (.box (-75) (-39) 32768) (.box (-75) (-37) 32768) (.box (-73) (-39) 32768) (.box (-73) (-37) 32768)) (.split (.box (-75) (-35) 32768) (.box (-75) (-33) 32768) (.box (-73) (-35) 32768) (.box (-73) (-33) 32768))),by decide +kernel⟩

private theorem part5n93 : Verified (leaf row5 295000 480000 889000) (-17) (-11) 8192 :=
  ⟨(.split (.box (-35) (-23) 16384) (.split (.box (-71) (-43) 32768) (.box (-71) (-41) 32768) (.box (-69) (-43) 32768) (.box (-69) (-41) 32768)) (.box (-33) (-23) 16384) (.box (-33) (-21) 16384)),by decide +kernel⟩

private theorem part5n95 : Verified (leaf row5 295000 480000 889000) (-35) (-19) 16384 :=
  ⟨(.split (.box (-71) (-39) 32768) (.box (-71) (-37) 32768) (.box (-69) (-39) 32768) (.split (.box (-139) (-75) 65536) (.box (-139) (-73) 65536) (.box (-137) (-75) 65536) (.box (-137) (-73) 65536))),by decide +kernel⟩

private theorem part5n96 : Verified (leaf row5 295000 480000 889000) (-35) (-17) 16384 :=
  ⟨(.split (.split (.box (-143) (-71) 65536) (.box (-143) (-69) 65536) (.box (-141) (-71) 65536) (.box (-141) (-69) 65536)) (.box (-71) (-33) 32768) (.box (-69) (-35) 32768) (.split (.box (-139) (-67) 65536) (.box (-139) (-65) 65536) (.box (-137) (-67) 65536) (.box (-137) (-65) 65536))),by decide +kernel⟩

private theorem part5n97 : Verified (leaf row5 295000 480000 889000) (-33) (-19) 16384 :=
  ⟨(.split (.box (-67) (-39) 32768) (.box (-67) (-37) 32768) (.box (-65) (-39) 32768) (.box (-65) (-37) 32768)),by decide +kernel⟩

private theorem part5n98 : Verified (leaf row5 295000 480000 889000) (-33) (-17) 16384 :=
  ⟨(.split (.split (.box (-135) (-71) 65536) (.box (-135) (-69) 65536) (.box (-133) (-71) 65536) (.box (-133) (-69) 65536)) (.split (.box (-135) (-67) 65536) (.box (-135) (-65) 65536) (.box (-133) (-67) 65536) (.box (-133) (-65) 65536)) (.box (-65) (-35) 32768) (.split (.box (-131) (-67) 65536) (.box (-131) (-65) 65536) (.box (-129) (-67) 65536) (.box (-129) (-65) 65536))),by decide +kernel⟩

private theorem part5n94 : Verified (leaf row5 295000 480000 889000) (-17) (-9) 8192 :=
  branch (-17) (-9) 8192 part5n95 part5n96 part5n97 part5n98

private theorem part5n90 : Verified (leaf row5 295000 480000 889000) (-9) (-5) 4096 :=
  branch (-9) (-5) 4096 part5n91 part5n92 part5n93 part5n94

private theorem part5n86 : Verified (leaf row5 295000 480000 889000) (-5) (-3) 2048 :=
  branch (-5) (-3) 2048 part5n87 part5n88 part5n89 part5n90

private theorem part5n100 : Verified (leaf row5 295000 480000 889000) (-11) (-3) 4096 :=
  ⟨(.split (.box (-23) (-7) 8192) (.box (-23) (-5) 8192) (.box (-21) (-7) 8192) (.box (-21) (-5) 8192)),by decide +kernel⟩

private theorem part5n101 : Verified (leaf row5 295000 480000 889000) (-11) (-1) 4096 :=
  ⟨(.box (-11) (-1) 4096),by decide +kernel⟩

private theorem part5n103 : Verified (leaf row5 295000 480000 889000) (-19) (-7) 8192 :=
  ⟨(.split (.box (-39) (-15) 16384) (.box (-39) (-13) 16384) (.box (-37) (-15) 16384) (.box (-37) (-13) 16384)),by decide +kernel⟩

private theorem part5n104 : Verified (leaf row5 295000 480000 889000) (-19) (-5) 8192 :=
  ⟨(.box (-19) (-5) 8192),by decide +kernel⟩

private theorem part5n106 : Verified (leaf row5 295000 480000 889000) (-35) (-15) 16384 :=
  ⟨(.split (.box (-71) (-31) 32768) (.box (-71) (-29) 32768) (.split (.box (-139) (-63) 65536) (.box (-139) (-61) 65536) (.box (-137) (-63) 65536) (.box (-137) (-61) 65536)) (.box (-69) (-29) 32768)),by decide +kernel⟩

private theorem part5n107 : Verified (leaf row5 295000 480000 889000) (-35) (-13) 16384 :=
  ⟨(.split (.box (-71) (-27) 32768) (.box (-71) (-25) 32768) (.box (-69) (-27) 32768) (.box (-69) (-25) 32768)),by decide +kernel⟩

private theorem part5n109 : Verified (leaf row5 295000 480000 889000) (-67) (-31) 32768 :=
  ⟨(.split (.box (-135) (-63) 65536) (.box (-135) (-61) 65536) (.box (-133) (-63) 65536) (.box (-133) (-61) 65536)),by decide +kernel⟩

private theorem part5n110 : Verified (leaf row5 295000 480000 889000) (-67) (-29) 32768 :=
  ⟨(.split (.box (-135) (-59) 65536) (.box (-135) (-57) 65536) (.box (-133) (-59) 65536) (.box (-133) (-57) 65536)),by decide +kernel⟩

private theorem part5n111 : Verified (leaf row5 295000 480000 889000) (-65) (-31) 32768 :=
  ⟨(.split (.box (-131) (-63) 65536) (.box (-131) (-61) 65536) (.box (-129) (-63) 65536) (.box (-129) (-61) 65536)),by decide +kernel⟩

private theorem part5n112 : Verified (leaf row5 295000 480000 889000) (-65) (-29) 32768 :=
  ⟨(.split (.box (-131) (-59) 65536) (.box (-131) (-57) 65536) (.box (-129) (-59) 65536) (.box (-129) (-57) 65536)),by decide +kernel⟩

private theorem part5n108 : Verified (leaf row5 295000 480000 889000) (-33) (-15) 16384 :=
  branch (-33) (-15) 16384 part5n109 part5n110 part5n111 part5n112

private theorem part5n113 : Verified (leaf row5 295000 480000 889000) (-33) (-13) 16384 :=
  ⟨(.split (.split (.box (-135) (-55) 65536) (.box (-135) (-53) 65536) (.box (-133) (-55) 65536) (.box (-133) (-53) 65536)) (.box (-67) (-25) 32768) (.split (.box (-131) (-55) 65536) (.box (-131) (-53) 65536) (.box (-129) (-55) 65536) (.box (-129) (-53) 65536)) (.split (.box (-131) (-51) 65536) (.box (-131) (-49) 65536) (.box (-129) (-51) 65536) (.box (-129) (-49) 65536))),by decide +kernel⟩

private theorem part5n105 : Verified (leaf row5 295000 480000 889000) (-17) (-7) 8192 :=
  branch (-17) (-7) 8192 part5n106 part5n107 part5n108 part5n113

private theorem part5n114 : Verified (leaf row5 295000 480000 889000) (-17) (-5) 8192 :=
  ⟨(.split (.box (-35) (-11) 16384) (.box (-35) (-9) 16384) (.split (.box (-67) (-23) 32768) (.box (-67) (-21) 32768) (.box (-65) (-23) 32768) (.box (-65) (-21) 32768)) (.box (-33) (-9) 16384)),by decide +kernel⟩

private theorem part5n102 : Verified (leaf row5 295000 480000 889000) (-9) (-3) 4096 :=
  branch (-9) (-3) 4096 part5n103 part5n104 part5n105 part5n114

private theorem part5n115 : Verified (leaf row5 295000 480000 889000) (-9) (-1) 4096 :=
  ⟨(.split (.box (-19) (-3) 8192) (.box (-19) (-1) 8192) (.split (.box (-35) (-7) 16384) (.box (-35) (-5) 16384) (.box (-33) (-7) 16384) (.box (-33) (-5) 16384)) (.box (-17) (-1) 8192)),by decide +kernel⟩

private theorem part5n99 : Verified (leaf row5 295000 480000 889000) (-5) (-1) 2048 :=
  branch (-5) (-1) 2048 part5n100 part5n101 part5n102 part5n115

private theorem part5n83 : Verified (leaf row5 295000 480000 889000) (-3) (-1) 1024 :=
  branch (-3) (-1) 1024 part5n84 part5n85 part5n86 part5n99

private theorem part5n116 : Verified (leaf row5 295000 480000 889000) (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.split (.box (-7) (-11) 4096) (.box (-7) (-9) 4096) (.box (-5) (-11) 4096) (.box (-5) (-9) 4096)) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem part5n119 : Verified (leaf row5 295000 480000 889000) (-7) (-7) 4096 :=
  ⟨(.split (.box (-15) (-15) 8192) (.box (-15) (-13) 8192) (.box (-13) (-15) 8192) (.box (-13) (-13) 8192)),by decide +kernel⟩

private theorem part5n120 : Verified (leaf row5 295000 480000 889000) (-7) (-5) 4096 :=
  ⟨(.split (.split (.box (-31) (-23) 16384) (.box (-31) (-21) 16384) (.box (-29) (-23) 16384) (.box (-29) (-21) 16384)) (.split (.box (-31) (-19) 16384) (.split (.box (-63) (-35) 32768) (.box (-63) (-33) 32768) (.box (-61) (-35) 32768) (.box (-61) (-33) 32768)) (.box (-29) (-19) 16384) (.box (-29) (-17) 16384)) (.box (-13) (-11) 8192) (.box (-13) (-9) 8192)),by decide +kernel⟩

private theorem part5n121 : Verified (leaf row5 295000 480000 889000) (-5) (-7) 4096 :=
  ⟨(.box (-5) (-7) 4096),by decide +kernel⟩

private theorem part5n122 : Verified (leaf row5 295000 480000 889000) (-5) (-5) 4096 :=
  ⟨(.box (-5) (-5) 4096),by decide +kernel⟩

private theorem part5n118 : Verified (leaf row5 295000 480000 889000) (-3) (-3) 2048 :=
  branch (-3) (-3) 2048 part5n119 part5n120 part5n121 part5n122

private theorem part5n126 : Verified (leaf row5 295000 480000 889000) (-31) (-15) 16384 :=
  ⟨(.split (.box (-63) (-31) 32768) (.split (.box (-127) (-59) 65536) (.box (-127) (-57) 65536) (.box (-125) (-59) 65536) (.box (-125) (-57) 65536)) (.box (-61) (-31) 32768) (.box (-61) (-29) 32768)),by decide +kernel⟩

private theorem part5n127 : Verified (leaf row5 295000 480000 889000) (-31) (-13) 16384 :=
  ⟨(.split (.split (.box (-127) (-55) 65536) (.box (-127) (-53) 65536) (.box (-125) (-55) 65536) (.box (-125) (-53) 65536)) (.box (-63) (-25) 32768) (.box (-61) (-27) 32768) (.box (-61) (-25) 32768)),by decide +kernel⟩

private theorem part5n128 : Verified (leaf row5 295000 480000 889000) (-29) (-15) 16384 :=
  ⟨(.box (-29) (-15) 16384),by decide +kernel⟩

private theorem part5n129 : Verified (leaf row5 295000 480000 889000) (-29) (-13) 16384 :=
  ⟨(.split (.box (-59) (-27) 32768) (.box (-59) (-25) 32768) (.box (-57) (-27) 32768) (.box (-57) (-25) 32768)),by decide +kernel⟩

private theorem part5n125 : Verified (leaf row5 295000 480000 889000) (-15) (-7) 8192 :=
  branch (-15) (-7) 8192 part5n126 part5n127 part5n128 part5n129

private theorem part5n131 : Verified (leaf row5 295000 480000 889000) (-31) (-11) 16384 :=
  ⟨(.split (.box (-63) (-23) 32768) (.box (-63) (-21) 32768) (.box (-61) (-23) 32768) (.box (-61) (-21) 32768)),by decide +kernel⟩

private theorem part5n132 : Verified (leaf row5 295000 480000 889000) (-31) (-9) 16384 :=
  ⟨(.split (.box (-63) (-19) 32768) (.box (-63) (-17) 32768) (.box (-61) (-19) 32768) (.box (-61) (-17) 32768)),by decide +kernel⟩

private theorem part5n133 : Verified (leaf row5 295000 480000 889000) (-29) (-11) 16384 :=
  ⟨(.split (.box (-59) (-23) 32768) (.box (-59) (-21) 32768) (.box (-57) (-23) 32768) (.box (-57) (-21) 32768)),by decide +kernel⟩

private theorem part5n134 : Verified (leaf row5 295000 480000 889000) (-29) (-9) 16384 :=
  ⟨(.split (.box (-59) (-19) 32768) (.box (-59) (-17) 32768) (.box (-57) (-19) 32768) (.box (-57) (-17) 32768)),by decide +kernel⟩

private theorem part5n130 : Verified (leaf row5 295000 480000 889000) (-15) (-5) 8192 :=
  branch (-15) (-5) 8192 part5n131 part5n132 part5n133 part5n134

private theorem part5n135 : Verified (leaf row5 295000 480000 889000) (-13) (-7) 8192 :=
  ⟨(.split (.box (-27) (-15) 16384) (.box (-27) (-13) 16384) (.box (-25) (-15) 16384) (.box (-25) (-13) 16384)),by decide +kernel⟩

private theorem part5n136 : Verified (leaf row5 295000 480000 889000) (-13) (-5) 8192 :=
  ⟨(.split (.box (-27) (-11) 16384) (.split (.box (-55) (-19) 32768) (.box (-55) (-17) 32768) (.box (-53) (-19) 32768) (.box (-53) (-17) 32768)) (.box (-25) (-11) 16384) (.box (-25) (-9) 16384)),by decide +kernel⟩

private theorem part5n124 : Verified (leaf row5 295000 480000 889000) (-7) (-3) 4096 :=
  branch (-7) (-3) 4096 part5n125 part5n130 part5n135 part5n136

private theorem part5n138 : Verified (leaf row5 295000 480000 889000) (-15) (-3) 8192 :=
  ⟨(.split (.split (.box (-63) (-15) 32768) (.box (-63) (-13) 32768) (.box (-61) (-15) 32768) (.box (-61) (-13) 32768)) (.box (-31) (-5) 16384) (.split (.box (-59) (-15) 32768) (.box (-59) (-13) 32768) (.box (-57) (-15) 32768) (.box (-57) (-13) 32768)) (.split (.box (-59) (-11) 32768) (.box (-59) (-9) 32768) (.box (-57) (-11) 32768) (.box (-57) (-9) 32768))),by decide +kernel⟩

private theorem part5n139 : Verified (leaf row5 295000 480000 889000) (-15) (-1) 8192 :=
  ⟨(.split (.box (-31) (-3) 16384) (.box (-31) (-1) 16384) (.box (-29) (-3) 16384) (.box (-29) (-1) 16384)),by decide +kernel⟩

private theorem part5n140 : Verified (leaf row5 295000 480000 889000) (-13) (-3) 8192 :=
  ⟨(.split (.split (.box (-55) (-15) 32768) (.box (-55) (-13) 32768) (.box (-53) (-15) 32768) (.box (-53) (-13) 32768)) (.box (-27) (-5) 16384) (.box (-25) (-7) 16384) (.split (.box (-51) (-11) 32768) (.box (-51) (-9) 32768) (.box (-49) (-11) 32768) (.box (-49) (-9) 32768))),by decide +kernel⟩

private theorem part5n141 : Verified (leaf row5 295000 480000 889000) (-13) (-1) 8192 :=
  ⟨(.split (.split (.box (-55) (-7) 32768) (.box (-55) (-5) 32768) (.box (-53) (-7) 32768) (.box (-53) (-5) 32768)) (.split (.box (-55) (-3) 32768) (.box (-55) (-1) 32768) (.box (-53) (-3) 32768) (.box (-53) (-1) 32768)) (.split (.box (-51) (-7) 32768) (.box (-51) (-5) 32768) (.box (-49) (-7) 32768) (.box (-49) (-5) 32768)) (.box (-25) (-1) 16384)),by decide +kernel⟩

private theorem part5n137 : Verified (leaf row5 295000 480000 889000) (-7) (-1) 4096 :=
  branch (-7) (-1) 4096 part5n138 part5n139 part5n140 part5n141

private theorem part5n142 : Verified (leaf row5 295000 480000 889000) (-5) (-3) 4096 :=
  ⟨(.split (.box (-11) (-7) 8192) (.box (-11) (-5) 8192) (.box (-9) (-7) 8192) (.box (-9) (-5) 8192)),by decide +kernel⟩

private theorem part5n143 : Verified (leaf row5 295000 480000 889000) (-5) (-1) 4096 :=
  ⟨(.split (.split (.box (-23) (-7) 16384) (.box (-23) (-5) 16384) (.box (-21) (-7) 16384) (.box (-21) (-5) 16384)) (.split (.box (-23) (-3) 16384) (.split (.box (-47) (-3) 32768) (.box (-47) (-1) 32768) (.box (-45) (-3) 32768) (.box (-45) (-1) 32768)) (.box (-21) (-3) 16384) (.box (-21) (-1) 16384)) (.box (-9) (-3) 8192) (.box (-9) (-1) 8192)),by decide +kernel⟩

private theorem part5n123 : Verified (leaf row5 295000 480000 889000) (-3) (-1) 2048 :=
  branch (-3) (-1) 2048 part5n124 part5n137 part5n142 part5n143

private theorem part5n144 : Verified (leaf row5 295000 480000 889000) (-1) (-3) 2048 :=
  ⟨(.box (-1) (-3) 2048),by decide +kernel⟩

private theorem part5n145 : Verified (leaf row5 295000 480000 889000) (-1) (-1) 2048 :=
  ⟨(.split (.box (-3) (-3) 4096) (.box (-3) (-1) 4096) (.box (-1) (-3) 4096) (.box (-1) (-1) 4096)),by decide +kernel⟩

private theorem part5n117 : Verified (leaf row5 295000 480000 889000) (-1) (-1) 1024 :=
  branch (-1) (-1) 1024 part5n118 part5n123 part5n144 part5n145

private theorem part5n77 : Verified (leaf row5 295000 480000 889000) (-1) (-1) 512 :=
  branch (-1) (-1) 512 part5n78 part5n83 part5n116 part5n117

private theorem part5n73 : Verified (leaf row5 295000 480000 889000) (-1) (-1) 256 :=
  branch (-1) (-1) 256 part5n74 part5n75 part5n76 part5n77

private theorem part5n65 : Verified (leaf row5 295000 480000 889000) (-1) (-1) 128 :=
  branch (-1) (-1) 128 part5n66 part5n67 part5n72 part5n73

private theorem part5n57 : Verified (leaf row5 295000 480000 889000) (-1) (-1) 64 :=
  branch (-1) (-1) 64 part5n58 part5n59 part5n64 part5n65

private theorem part5n49 : Verified (leaf row5 295000 480000 889000) (-1) (-1) 32 :=
  branch (-1) (-1) 32 part5n50 part5n51 part5n56 part5n57

private theorem part5n37 : Verified (leaf row5 295000 480000 889000) (-1) (-1) 16 :=
  branch (-1) (-1) 16 part5n38 part5n39 part5n48 part5n49

private theorem part5n17 : Verified (leaf row5 295000 480000 889000) (-1) (-1) 8 :=
  branch (-1) (-1) 8 part5n18 part5n19 part5n36 part5n37

private theorem part5n5 : Verified (leaf row5 295000 480000 889000) (-1) (-1) 4 :=
  branch (-1) (-1) 4 part5n6 part5n7 part5n16 part5n17

private theorem part5n1 : Verified (leaf row5 295000 480000 889000) (-1) (-1) 2 :=
  branch (-1) (-1) 2 part5n2 part5n3 part5n4 part5n5

private theorem part5n147 : Verified (leaf row5 295000 480000 889000) (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem part5n148 : Verified (leaf row5 295000 480000 889000) (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem part5n151 : Verified (leaf row5 295000 480000 889000) (-7) 1 16 :=
  ⟨(.box (-7) 1 16),by decide +kernel⟩

private theorem part5n152 : Verified (leaf row5 295000 480000 889000) (-7) 3 16 :=
  ⟨(.box (-7) 3 16),by decide +kernel⟩

private theorem part5n154 : Verified (leaf row5 295000 480000 889000) (-11) 1 32 :=
  ⟨(.split (.box (-23) 1 64) (.box (-23) 3 64) (.box (-21) 1 64) (.box (-21) 3 64)),by decide +kernel⟩

private theorem part5n155 : Verified (leaf row5 295000 480000 889000) (-11) 3 32 :=
  ⟨(.box (-11) 3 32),by decide +kernel⟩

private theorem part5n156 : Verified (leaf row5 295000 480000 889000) (-9) 1 32 :=
  ⟨(.split (.split (.box (-39) 1 128) (.box (-39) 3 128) (.box (-37) 1 128) (.box (-37) 3 128)) (.box (-19) 3 64) (.split (.box (-35) 1 128) (.box (-35) 3 128) (.box (-33) 1 128) (.box (-33) 3 128)) (.split (.box (-35) 5 128) (.box (-35) 7 128) (.box (-33) 5 128) (.box (-33) 7 128))),by decide +kernel⟩

private theorem part5n157 : Verified (leaf row5 295000 480000 889000) (-9) 3 32 :=
  ⟨(.box (-9) 3 32),by decide +kernel⟩

private theorem part5n153 : Verified (leaf row5 295000 480000 889000) (-5) 1 16 :=
  branch (-5) 1 16 part5n154 part5n155 part5n156 part5n157

private theorem part5n158 : Verified (leaf row5 295000 480000 889000) (-5) 3 16 :=
  ⟨(.box (-5) 3 16),by decide +kernel⟩

private theorem part5n150 : Verified (leaf row5 295000 480000 889000) (-3) 1 8 :=
  branch (-3) 1 8 part5n151 part5n152 part5n153 part5n158

private theorem part5n159 : Verified (leaf row5 295000 480000 889000) (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem part5n163 : Verified (leaf row5 295000 480000 889000) (-15) 1 64 :=
  ⟨(.split (.box (-31) 1 128) (.box (-31) 3 128) (.box (-29) 1 128) (.box (-29) 3 128)),by decide +kernel⟩

private theorem part5n164 : Verified (leaf row5 295000 480000 889000) (-15) 3 64 :=
  ⟨(.split (.box (-31) 5 128) (.box (-31) 7 128) (.box (-29) 5 128) (.box (-29) 7 128)),by decide +kernel⟩

private theorem part5n165 : Verified (leaf row5 295000 480000 889000) (-13) 1 64 :=
  ⟨(.split (.box (-27) 1 128) (.box (-27) 3 128) (.box (-25) 1 128) (.box (-25) 3 128)),by decide +kernel⟩

private theorem part5n166 : Verified (leaf row5 295000 480000 889000) (-13) 3 64 :=
  ⟨(.split (.box (-27) 5 128) (.box (-27) 7 128) (.box (-25) 5 128) (.box (-25) 7 128)),by decide +kernel⟩

private theorem part5n162 : Verified (leaf row5 295000 480000 889000) (-7) 1 32 :=
  branch (-7) 1 32 part5n163 part5n164 part5n165 part5n166

private theorem part5n167 : Verified (leaf row5 295000 480000 889000) (-7) 3 32 :=
  ⟨(.split (.box (-15) 5 64) (.box (-15) 7 64) (.split (.box (-27) 9 128) (.box (-27) 11 128) (.box (-25) 9 128) (.box (-25) 11 128)) (.box (-13) 7 64)),by decide +kernel⟩

private theorem part5n169 : Verified (leaf row5 295000 480000 889000) (-11) 1 64 :=
  ⟨(.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)),by decide +kernel⟩

private theorem part5n170 : Verified (leaf row5 295000 480000 889000) (-11) 3 64 :=
  ⟨(.split (.box (-23) 5 128) (.box (-23) 7 128) (.box (-21) 5 128) (.box (-21) 7 128)),by decide +kernel⟩

private theorem part5n171 : Verified (leaf row5 295000 480000 889000) (-9) 1 64 :=
  ⟨(.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)),by decide +kernel⟩

private theorem part5n172 : Verified (leaf row5 295000 480000 889000) (-9) 3 64 :=
  ⟨(.split (.box (-19) 5 128) (.box (-19) 7 128) (.box (-17) 5 128) (.box (-17) 7 128)),by decide +kernel⟩

private theorem part5n168 : Verified (leaf row5 295000 480000 889000) (-5) 1 32 :=
  branch (-5) 1 32 part5n169 part5n170 part5n171 part5n172

private theorem part5n173 : Verified (leaf row5 295000 480000 889000) (-5) 3 32 :=
  ⟨(.split (.split (.box (-23) 9 128) (.box (-23) 11 128) (.box (-21) 9 128) (.box (-21) 11 128)) (.box (-11) 7 64) (.split (.box (-19) 9 128) (.box (-19) 11 128) (.box (-17) 9 128) (.box (-17) 11 128)) (.split (.box (-19) 13 128) (.box (-19) 15 128) (.box (-17) 13 128) (.box (-17) 15 128))),by decide +kernel⟩

private theorem part5n161 : Verified (leaf row5 295000 480000 889000) (-3) 1 16 :=
  branch (-3) 1 16 part5n162 part5n167 part5n168 part5n173

private theorem part5n174 : Verified (leaf row5 295000 480000 889000) (-3) 3 16 :=
  ⟨(.split (.box (-7) 5 32) (.box (-7) 7 32) (.split (.box (-11) 9 64) (.box (-11) 11 64) (.box (-9) 9 64) (.split (.box (-19) 21 128) (.box (-19) 23 128) (.box (-17) 21 128) (.box (-17) 23 128))) (.box (-5) 7 32)),by decide +kernel⟩

private theorem part5n177 : Verified (leaf row5 295000 480000 889000) (-7) 1 64 :=
  ⟨(.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)),by decide +kernel⟩

private theorem part5n178 : Verified (leaf row5 295000 480000 889000) (-7) 3 64 :=
  ⟨(.split (.box (-15) 5 128) (.box (-15) 7 128) (.box (-13) 5 128) (.box (-13) 7 128)),by decide +kernel⟩

private theorem part5n179 : Verified (leaf row5 295000 480000 889000) (-5) 1 64 :=
  ⟨(.split (.box (-11) 1 128) (.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))),by decide +kernel⟩

private theorem part5n180 : Verified (leaf row5 295000 480000 889000) (-5) 3 64 :=
  ⟨(.split (.split (.box (-23) 9 256) (.box (-23) 11 256) (.box (-21) 9 256) (.box (-21) 11 256)) (.box (-11) 7 128) (.split (.box (-19) 9 256) (.box (-19) 11 256) (.box (-17) 9 256) (.box (-17) 11 256)) (.split (.box (-19) 13 256) (.box (-19) 15 256) (.box (-17) 13 256) (.box (-17) 15 256))),by decide +kernel⟩

private theorem part5n176 : Verified (leaf row5 295000 480000 889000) (-3) 1 32 :=
  branch (-3) 1 32 part5n177 part5n178 part5n179 part5n180

private theorem part5n182 : Verified (leaf row5 295000 480000 889000) (-7) 5 64 :=
  ⟨(.split (.box (-15) 9 128) (.box (-15) 11 128) (.box (-13) 9 128) (.box (-13) 11 128)),by decide +kernel⟩

private theorem part5n183 : Verified (leaf row5 295000 480000 889000) (-7) 7 64 :=
  ⟨(.split (.box (-15) 13 128) (.box (-15) 15 128) (.box (-13) 13 128) (.box (-13) 15 128)),by decide +kernel⟩

private theorem part5n184 : Verified (leaf row5 295000 480000 889000) (-5) 5 64 :=
  ⟨(.split (.box (-11) 9 128) (.box (-11) 11 128) (.box (-9) 9 128) (.box (-9) 11 128)),by decide +kernel⟩

private theorem part5n185 : Verified (leaf row5 295000 480000 889000) (-5) 7 64 :=
  ⟨(.split (.box (-11) 13 128) (.box (-11) 15 128) (.box (-9) 13 128) (.box (-9) 15 128)),by decide +kernel⟩

private theorem part5n181 : Verified (leaf row5 295000 480000 889000) (-3) 3 32 :=
  branch (-3) 3 32 part5n182 part5n183 part5n184 part5n185

private theorem part5n188 : Verified (leaf row5 295000 480000 889000) (-7) 1 128 :=
  ⟨(.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)),by decide +kernel⟩

private theorem part5n189 : Verified (leaf row5 295000 480000 889000) (-7) 3 128 :=
  ⟨(.split (.box (-15) 5 256) (.box (-15) 7 256) (.split (.box (-27) 9 512) (.box (-27) 11 512) (.box (-25) 9 512) (.box (-25) 11 512)) (.split (.box (-27) 13 512) (.box (-27) 15 512) (.box (-25) 13 512) (.box (-25) 15 512))),by decide +kernel⟩

private theorem part5n191 : Verified (leaf row5 295000 480000 889000) (-11) 1 256 :=
  ⟨(.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)),by decide +kernel⟩

private theorem part5n192 : Verified (leaf row5 295000 480000 889000) (-11) 3 256 :=
  ⟨(.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)),by decide +kernel⟩

private theorem part5n193 : Verified (leaf row5 295000 480000 889000) (-9) 1 256 :=
  ⟨(.split (.box (-19) 1 512) (.box (-19) 3 512) (.box (-17) 1 512) (.split (.box (-35) 5 1024) (.box (-35) 7 1024) (.box (-33) 5 1024) (.box (-33) 7 1024))),by decide +kernel⟩

private theorem part5n195 : Verified (leaf row5 295000 480000 889000) (-19) 5 512 :=
  ⟨(.split (.box (-39) 9 1024) (.box (-39) 11 1024) (.box (-37) 9 1024) (.box (-37) 11 1024)),by decide +kernel⟩

private theorem part5n196 : Verified (leaf row5 295000 480000 889000) (-19) 7 512 :=
  ⟨(.split (.box (-39) 13 1024) (.box (-39) 15 1024) (.box (-37) 13 1024) (.box (-37) 15 1024)),by decide +kernel⟩

private theorem part5n197 : Verified (leaf row5 295000 480000 889000) (-17) 5 512 :=
  ⟨(.split (.box (-35) 9 1024) (.box (-35) 11 1024) (.box (-33) 9 1024) (.split (.box (-67) 21 2048) (.box (-67) 23 2048) (.box (-65) 21 2048) (.box (-65) 23 2048))),by decide +kernel⟩

private theorem part5n199 : Verified (leaf row5 295000 480000 889000) (-35) 13 1024 :=
  ⟨(.split (.box (-71) 25 2048) (.box (-71) 27 2048) (.box (-69) 25 2048) (.box (-69) 27 2048)),by decide +kernel⟩

private theorem part5n200 : Verified (leaf row5 295000 480000 889000) (-35) 15 1024 :=
  ⟨(.box (-35) 15 1024),by decide +kernel⟩

private theorem part5n201 : Verified (leaf row5 295000 480000 889000) (-33) 13 1024 :=
  ⟨(.split (.box (-67) 25 2048) (.box (-67) 27 2048) (.split (.box (-131) 49 4096) (.box (-131) 51 4096) (.box (-129) 49 4096) (.box (-129) 51 4096)) (.box (-65) 27 2048)),by decide +kernel⟩

private theorem part5n202 : Verified (leaf row5 295000 480000 889000) (-33) 15 1024 :=
  ⟨(.split (.box (-67) 29 2048) (.box (-67) 31 2048) (.box (-65) 29 2048) (.box (-65) 31 2048)),by decide +kernel⟩

private theorem part5n198 : Verified (leaf row5 295000 480000 889000) (-17) 7 512 :=
  branch (-17) 7 512 part5n199 part5n200 part5n201 part5n202

private theorem part5n194 : Verified (leaf row5 295000 480000 889000) (-9) 3 256 :=
  branch (-9) 3 256 part5n195 part5n196 part5n197 part5n198

private theorem part5n190 : Verified (leaf row5 295000 480000 889000) (-5) 1 128 :=
  branch (-5) 1 128 part5n191 part5n192 part5n193 part5n194

private theorem part5n204 : Verified (leaf row5 295000 480000 889000) (-11) 5 256 :=
  ⟨(.split (.box (-23) 9 512) (.box (-23) 11 512) (.box (-21) 9 512) (.box (-21) 11 512)),by decide +kernel⟩

private theorem part5n205 : Verified (leaf row5 295000 480000 889000) (-11) 7 256 :=
  ⟨(.split (.box (-23) 13 512) (.box (-23) 15 512) (.box (-21) 13 512) (.box (-21) 15 512)),by decide +kernel⟩

private theorem part5n206 : Verified (leaf row5 295000 480000 889000) (-9) 5 256 :=
  ⟨(.split (.split (.box (-39) 17 1024) (.box (-39) 19 1024) (.box (-37) 17 1024) (.box (-37) 19 1024)) (.box (-19) 11 512) (.split (.box (-35) 17 1024) (.box (-35) 19 1024) (.box (-33) 17 1024) (.box (-33) 19 1024)) (.box (-17) 11 512)),by decide +kernel⟩

private theorem part5n207 : Verified (leaf row5 295000 480000 889000) (-9) 7 256 :=
  ⟨(.split (.box (-19) 13 512) (.box (-19) 15 512) (.box (-17) 13 512) (.box (-17) 15 512)),by decide +kernel⟩

private theorem part5n203 : Verified (leaf row5 295000 480000 889000) (-5) 3 128 :=
  branch (-5) 3 128 part5n204 part5n205 part5n206 part5n207

private theorem part5n187 : Verified (leaf row5 295000 480000 889000) (-3) 1 64 :=
  branch (-3) 1 64 part5n188 part5n189 part5n190 part5n203

private theorem part5n209 : Verified (leaf row5 295000 480000 889000) (-7) 5 128 :=
  ⟨(.split (.box (-15) 9 256) (.box (-15) 11 256) (.box (-13) 9 256) (.box (-13) 11 256)),by decide +kernel⟩

private theorem part5n210 : Verified (leaf row5 295000 480000 889000) (-7) 7 128 :=
  ⟨(.split (.box (-15) 13 256) (.box (-15) 15 256) (.box (-13) 13 256) (.box (-13) 15 256)),by decide +kernel⟩

private theorem part5n211 : Verified (leaf row5 295000 480000 889000) (-5) 5 128 :=
  ⟨(.split (.box (-11) 9 256) (.box (-11) 11 256) (.box (-9) 9 256) (.box (-9) 11 256)),by decide +kernel⟩

private theorem part5n212 : Verified (leaf row5 295000 480000 889000) (-5) 7 128 :=
  ⟨(.split (.box (-11) 13 256) (.box (-11) 15 256) (.box (-9) 13 256) (.box (-9) 15 256)),by decide +kernel⟩

private theorem part5n208 : Verified (leaf row5 295000 480000 889000) (-3) 3 64 :=
  branch (-3) 3 64 part5n209 part5n210 part5n211 part5n212

private theorem part5n215 : Verified (leaf row5 295000 480000 889000) (-7) 1 256 :=
  ⟨(.split (.box (-15) 1 512) (.split (.box (-31) 5 1024) (.box (-31) 7 1024) (.box (-29) 5 1024) (.box (-29) 7 1024)) (.split (.box (-27) 1 1024) (.box (-27) 3 1024) (.box (-25) 1 1024) (.box (-25) 3 1024)) (.split (.box (-27) 5 1024) (.box (-27) 7 1024) (.box (-25) 5 1024) (.box (-25) 7 1024))),by decide +kernel⟩

private theorem part5n218 : Verified (leaf row5 295000 480000 889000) (-31) 9 1024 :=
  ⟨(.split (.box (-63) 17 2048) (.box (-63) 19 2048) (.box (-61) 17 2048) (.box (-61) 19 2048)),by decide +kernel⟩

private theorem part5n220 : Verified (leaf row5 295000 480000 889000) (-63) 21 2048 :=
  ⟨(.box (-63) 21 2048),by decide +kernel⟩

private theorem part5n221 : Verified (leaf row5 295000 480000 889000) (-63) 23 2048 :=
  ⟨(.split (.box (-127) 45 4096) (.box (-127) 47 4096) (.box (-125) 45 4096) (.box (-125) 47 4096)),by decide +kernel⟩

private theorem part5n222 : Verified (leaf row5 295000 480000 889000) (-61) 21 2048 :=
  ⟨(.box (-61) 21 2048),by decide +kernel⟩

private theorem part5n223 : Verified (leaf row5 295000 480000 889000) (-61) 23 2048 :=
  ⟨(.split (.box (-123) 45 4096) (.split (.box (-247) 93 8192) (.box (-247) 95 8192) (.box (-245) 93 8192) (.box (-245) 95 8192)) (.box (-121) 45 4096) (.split (.box (-243) 93 8192) (.box (-243) 95 8192) (.box (-241) 93 8192) (.split (.box (-483) 189 16384) (.box (-483) 191 16384) (.box (-481) 189 16384) (.box (-481) 191 16384)))),by decide +kernel⟩

private theorem part5n219 : Verified (leaf row5 295000 480000 889000) (-31) 11 1024 :=
  branch (-31) 11 1024 part5n220 part5n221 part5n222 part5n223

private theorem part5n224 : Verified (leaf row5 295000 480000 889000) (-29) 9 1024 :=
  ⟨(.split (.box (-59) 17 2048) (.box (-59) 19 2048) (.box (-57) 17 2048) (.box (-57) 19 2048)),by decide +kernel⟩

private theorem part5n226 : Verified (leaf row5 295000 480000 889000) (-59) 21 2048 :=
  ⟨(.split (.box (-119) 41 4096) (.box (-119) 43 4096) (.box (-117) 41 4096) (.box (-117) 43 4096)),by decide +kernel⟩

private theorem part5n227 : Verified (leaf row5 295000 480000 889000) (-59) 23 2048 :=
  ⟨(.split (.box (-119) 45 4096) (.split (.box (-239) 93 8192) (.split (.box (-479) 189 16384) (.box (-479) 191 16384) (.box (-477) 189 16384) (.box (-477) 191 16384)) (.box (-237) 93 8192) (.box (-237) 95 8192)) (.box (-117) 45 4096) (.split (.box (-235) 93 8192) (.box (-235) 95 8192) (.box (-233) 93 8192) (.box (-233) 95 8192))),by decide +kernel⟩

private theorem part5n228 : Verified (leaf row5 295000 480000 889000) (-57) 21 2048 :=
  ⟨(.box (-57) 21 2048),by decide +kernel⟩

private theorem part5n229 : Verified (leaf row5 295000 480000 889000) (-57) 23 2048 :=
  ⟨(.split (.box (-115) 45 4096) (.box (-115) 47 4096) (.box (-113) 45 4096) (.box (-113) 47 4096)),by decide +kernel⟩

private theorem part5n225 : Verified (leaf row5 295000 480000 889000) (-29) 11 1024 :=
  branch (-29) 11 1024 part5n226 part5n227 part5n228 part5n229

private theorem part5n217 : Verified (leaf row5 295000 480000 889000) (-15) 5 512 :=
  branch (-15) 5 512 part5n218 part5n219 part5n224 part5n225

private theorem part5n232 : Verified (leaf row5 295000 480000 889000) (-63) 25 2048 :=
  ⟨(.split (.box (-127) 49 4096) (.box (-127) 51 4096) (.split (.box (-251) 97 8192) (.box (-251) 99 8192) (.box (-249) 97 8192) (.box (-249) 99 8192)) (.box (-125) 51 4096)),by decide +kernel⟩

private theorem part5n233 : Verified (leaf row5 295000 480000 889000) (-63) 27 2048 :=
  ⟨(.split (.box (-127) 53 4096) (.box (-127) 55 4096) (.box (-125) 53 4096) (.box (-125) 55 4096)),by decide +kernel⟩

private theorem part5n235 : Verified (leaf row5 295000 480000 889000) (-123) 49 4096 :=
  ⟨(.split (.box (-247) 97 8192) (.box (-247) 99 8192) (.split (.box (-491) 193 16384) (.box (-491) 195 16384) (.box (-489) 193 16384) (.box (-489) 195 16384)) (.split (.box (-491) 197 16384) (.box (-491) 199 16384) (.box (-489) 197 16384) (.box (-489) 199 16384))),by decide +kernel⟩

private theorem part5n236 : Verified (leaf row5 295000 480000 889000) (-123) 51 4096 :=
  ⟨(.split (.box (-247) 101 8192) (.box (-247) 103 8192) (.split (.box (-491) 201 16384) (.box (-491) 203 16384) (.box (-489) 201 16384) (.box (-489) 203 16384)) (.box (-245) 103 8192)),by decide +kernel⟩

private theorem part5n238 : Verified (leaf row5 295000 480000 889000) (-243) 97 8192 :=
  ⟨(.split (.box (-487) 193 16384) (.box (-487) 195 16384) (.box (-485) 193 16384) (.split (.box (-971) 389 32768) (.box (-971) 391 32768) (.box (-969) 389 32768) (.box (-969) 391 32768))),by decide +kernel⟩

private theorem part5n240 : Verified (leaf row5 295000 480000 889000) (-487) 197 16384 :=
  ⟨(.split (.box (-975) 393 32768) (.box (-975) 395 32768) (.box (-973) 393 32768) (.box (-973) 395 32768)),by decide +kernel⟩

private theorem part5n241 : Verified (leaf row5 295000 480000 889000) (-487) 199 16384 :=
  ⟨(.box (-487) 199 16384),by decide +kernel⟩

private theorem part5n242 : Verified (leaf row5 295000 480000 889000) (-485) 197 16384 :=
  ⟨(.split (.box (-971) 393 32768) (.box (-971) 395 32768) (.split (.box (-1939) 785 65536) (.box (-1939) 787 65536) (.box (-1937) 785 65536) (.box (-1937) 787 65536)) (.split (.box (-1939) 789 65536) (.box (-1939) 791 65536) (.box (-1937) 789 65536) (.box (-1937) 791 65536))),by decide +kernel⟩

private theorem part5n243 : Verified (leaf row5 295000 480000 889000) (-485) 199 16384 :=
  ⟨(.split (.box (-971) 397 32768) (.box (-971) 399 32768) (.box (-969) 397 32768) (.box (-969) 399 32768)),by decide +kernel⟩

private theorem part5n239 : Verified (leaf row5 295000 480000 889000) (-243) 99 8192 :=
  branch (-243) 99 8192 part5n240 part5n241 part5n242 part5n243

private theorem part5n245 : Verified (leaf row5 295000 480000 889000) (-483) 193 16384 :=
  ⟨(.box (-483) 193 16384),by decide +kernel⟩

private theorem part5n246 : Verified (leaf row5 295000 480000 889000) (-483) 195 16384 :=
  ⟨(.split (.box (-967) 389 32768) (.split (.box (-1935) 781 65536) (.box (-1935) 783 65536) (.box (-1933) 781 65536) (.box (-1933) 783 65536)) (.box (-965) 389 32768) (.split (.box (-1931) 781 65536) (.box (-1931) 783 65536) (.box (-1929) 781 65536) (.box (-1929) 783 65536))),by decide +kernel⟩

private theorem part5n247 : Verified (leaf row5 295000 480000 889000) (-481) 193 16384 :=
  ⟨(.box (-481) 193 16384),by decide +kernel⟩

private theorem part5n248 : Verified (leaf row5 295000 480000 889000) (-481) 195 16384 :=
  ⟨(.split (.box (-963) 389 32768) (.split (.box (-1927) 781 65536) (.box (-1927) 783 65536) (.box (-1925) 781 65536) (.box (-1925) 783 65536)) (.box (-961) 389 32768) (.box (-961) 391 32768)),by decide +kernel⟩

private theorem part5n244 : Verified (leaf row5 295000 480000 889000) (-241) 97 8192 :=
  branch (-241) 97 8192 part5n245 part5n246 part5n247 part5n248

private theorem part5n252 : Verified (leaf row5 295000 480000 889000) (-1935) 785 65536 :=
  ⟨(.box (-1935) 785 65536),by decide +kernel⟩

private theorem part5n253 : Verified (leaf row5 295000 480000 889000) (-1935) 787 65536 :=
  ⟨(.split (.box (-3871) 1573 131072) (.box (-3871) 1575 131072) (.box (-3869) 1573 131072) (.box (-3869) 1575 131072)),by decide +kernel⟩

private theorem part5n254 : Verified (leaf row5 295000 480000 889000) (-1933) 785 65536 :=
  ⟨(.split (.box (-3867) 1569 131072) (.box (-3867) 1571 131072) (.box (-3865) 1569 131072) (.box (-3865) 1571 131072)),by decide +kernel⟩

private theorem part5n255 : Verified (leaf row5 295000 480000 889000) (-1933) 787 65536 :=
  ⟨(.split (.box (-3867) 1573 131072) (.box (-3867) 1575 131072) (.box (-3865) 1573 131072) (.split (.box (-7731) 3149 262144) (.box (-7731) 3151 262144) (.box (-7729) 3149 262144) (.box (-7729) 3151 262144))),by decide +kernel⟩

private theorem part5n251 : Verified (leaf row5 295000 480000 889000) (-967) 393 32768 :=
  branch (-967) 393 32768 part5n252 part5n253 part5n254 part5n255

private theorem part5n256 : Verified (leaf row5 295000 480000 889000) (-967) 395 32768 :=
  ⟨(.split (.box (-1935) 789 65536) (.box (-1935) 791 65536) (.split (.box (-3867) 1577 131072) (.box (-3867) 1579 131072) (.box (-3865) 1577 131072) (.box (-3865) 1579 131072)) (.box (-1933) 791 65536)),by decide +kernel⟩

private theorem part5n258 : Verified (leaf row5 295000 480000 889000) (-1931) 785 65536 :=
  ⟨(.split (.box (-3863) 1569 131072) (.box (-3863) 1571 131072) (.box (-3861) 1569 131072) (.box (-3861) 1571 131072)),by decide +kernel⟩

private theorem part5n260 : Verified (leaf row5 295000 480000 889000) (-3863) 1573 131072 :=
  ⟨(.split (.box (-7727) 3145 262144) (.box (-7727) 3147 262144) (.box (-7725) 3145 262144) (.box (-7725) 3147 262144)),by decide +kernel⟩

private theorem part5n261 : Verified (leaf row5 295000 480000 889000) (-3863) 1575 131072 :=
  ⟨(.split (.box (-7727) 3149 262144) (.box (-7727) 3151 262144) (.box (-7725) 3149 262144) (.box (-7725) 3151 262144)),by decide +kernel⟩

private theorem part5n262 : Verified (leaf row5 295000 480000 889000) (-3861) 1573 131072 :=
  ⟨(.split (.box (-7723) 3145 262144) (.box (-7723) 3147 262144) (.box (-7721) 3145 262144) (.box (-7721) 3147 262144)),by decide +kernel⟩

private theorem part5n263 : Verified (leaf row5 295000 480000 889000) (-3861) 1575 131072 :=
  ⟨(.split (.box (-7723) 3149 262144) (.box (-7723) 3151 262144) (.box (-7721) 3149 262144) (.box (-7721) 3151 262144)),by decide +kernel⟩

private theorem part5n259 : Verified (leaf row5 295000 480000 889000) (-1931) 787 65536 :=
  branch (-1931) 787 65536 part5n260 part5n261 part5n262 part5n263

private theorem part5n264 : Verified (leaf row5 295000 480000 889000) (-1929) 785 65536 :=
  ⟨(.split (.box (-3859) 1569 131072) (.box (-3859) 1571 131072) (.box (-3857) 1569 131072) (.box (-3857) 1571 131072)),by decide +kernel⟩

private theorem part5n265 : Verified (leaf row5 295000 480000 889000) (-1929) 787 65536 :=
  ⟨(.split (.box (-3859) 1573 131072) (.split (.box (-7719) 3149 262144) (.box (-7719) 3151 262144) (.box (-7717) 3149 262144) (.box (-7717) 3151 262144)) (.box (-3857) 1573 131072) (.box (-3857) 1575 131072)),by decide +kernel⟩

private theorem part5n257 : Verified (leaf row5 295000 480000 889000) (-965) 393 32768 :=
  branch (-965) 393 32768 part5n258 part5n259 part5n264 part5n265

private theorem part5n267 : Verified (leaf row5 295000 480000 889000) (-1931) 789 65536 :=
  ⟨(.split (.split (.box (-7727) 3153 262144) (.box (-7727) 3155 262144) (.box (-7725) 3153 262144) (.box (-7725) 3155 262144)) (.box (-3863) 1579 131072) (.split (.box (-7723) 3153 262144) (.box (-7723) 3155 262144) (.box (-7721) 3153 262144) (.box (-7721) 3155 262144)) (.box (-3861) 1579 131072)),by decide +kernel⟩

private theorem part5n268 : Verified (leaf row5 295000 480000 889000) (-1931) 791 65536 :=
  ⟨(.box (-1931) 791 65536),by decide +kernel⟩

private theorem part5n269 : Verified (leaf row5 295000 480000 889000) (-1929) 789 65536 :=
  ⟨(.split (.box (-3859) 1577 131072) (.box (-3859) 1579 131072) (.box (-3857) 1577 131072) (.box (-3857) 1579 131072)),by decide +kernel⟩

private theorem part5n270 : Verified (leaf row5 295000 480000 889000) (-1929) 791 65536 :=
  ⟨(.box (-1929) 791 65536),by decide +kernel⟩

private theorem part5n266 : Verified (leaf row5 295000 480000 889000) (-965) 395 32768 :=
  branch (-965) 395 32768 part5n267 part5n268 part5n269 part5n270

private theorem part5n250 : Verified (leaf row5 295000 480000 889000) (-483) 197 16384 :=
  branch (-483) 197 16384 part5n251 part5n256 part5n257 part5n266

private theorem part5n271 : Verified (leaf row5 295000 480000 889000) (-483) 199 16384 :=
  ⟨(.split (.split (.box (-1935) 793 65536) (.box (-1935) 795 65536) (.box (-1933) 793 65536) (.box (-1933) 795 65536)) (.box (-967) 399 32768) (.split (.box (-1931) 793 65536) (.box (-1931) 795 65536) (.box (-1929) 793 65536) (.box (-1929) 795 65536)) (.box (-965) 399 32768)),by decide +kernel⟩

private theorem part5n273 : Verified (leaf row5 295000 480000 889000) (-963) 393 32768 :=
  ⟨(.split (.box (-1927) 785 65536) (.split (.box (-3855) 1573 131072) (.box (-3855) 1575 131072) (.box (-3853) 1573 131072) (.box (-3853) 1575 131072)) (.box (-1925) 785 65536) (.box (-1925) 787 65536)),by decide +kernel⟩

private theorem part5n274 : Verified (leaf row5 295000 480000 889000) (-963) 395 32768 :=
  ⟨(.split (.box (-1927) 789 65536) (.box (-1927) 791 65536) (.box (-1925) 789 65536) (.box (-1925) 791 65536)),by decide +kernel⟩

private theorem part5n275 : Verified (leaf row5 295000 480000 889000) (-961) 393 32768 :=
  ⟨(.split (.box (-1923) 785 65536) (.box (-1923) 787 65536) (.box (-1921) 785 65536) (.box (-1921) 787 65536)),by decide +kernel⟩

private theorem part5n276 : Verified (leaf row5 295000 480000 889000) (-961) 395 32768 :=
  ⟨(.box (-961) 395 32768),by decide +kernel⟩

private theorem part5n272 : Verified (leaf row5 295000 480000 889000) (-481) 197 16384 :=
  branch (-481) 197 16384 part5n273 part5n274 part5n275 part5n276

private theorem part5n277 : Verified (leaf row5 295000 480000 889000) (-481) 199 16384 :=
  ⟨(.split (.box (-963) 397 32768) (.box (-963) 399 32768) (.box (-961) 397 32768) (.box (-961) 399 32768)),by decide +kernel⟩

private theorem part5n249 : Verified (leaf row5 295000 480000 889000) (-241) 99 8192 :=
  branch (-241) 99 8192 part5n250 part5n271 part5n272 part5n277

private theorem part5n237 : Verified (leaf row5 295000 480000 889000) (-121) 49 4096 :=
  branch (-121) 49 4096 part5n238 part5n239 part5n244 part5n249

private theorem part5n278 : Verified (leaf row5 295000 480000 889000) (-121) 51 4096 :=
  ⟨(.split (.split (.box (-487) 201 16384) (.box (-487) 203 16384) (.box (-485) 201 16384) (.box (-485) 203 16384)) (.box (-243) 103 8192) (.split (.box (-483) 201 16384) (.box (-483) 203 16384) (.box (-481) 201 16384) (.box (-481) 203 16384)) (.box (-241) 103 8192)),by decide +kernel⟩

private theorem part5n234 : Verified (leaf row5 295000 480000 889000) (-61) 25 2048 :=
  branch (-61) 25 2048 part5n235 part5n236 part5n237 part5n278

private theorem part5n279 : Verified (leaf row5 295000 480000 889000) (-61) 27 2048 :=
  ⟨(.split (.box (-123) 53 4096) (.box (-123) 55 4096) (.box (-121) 53 4096) (.box (-121) 55 4096)),by decide +kernel⟩

private theorem part5n231 : Verified (leaf row5 295000 480000 889000) (-31) 13 1024 :=
  branch (-31) 13 1024 part5n232 part5n233 part5n234 part5n279

private theorem part5n280 : Verified (leaf row5 295000 480000 889000) (-31) 15 1024 :=
  ⟨(.split (.box (-63) 29 2048) (.box (-63) 31 2048) (.box (-61) 29 2048) (.box (-61) 31 2048)),by decide +kernel⟩

private theorem part5n284 : Verified (leaf row5 295000 480000 889000) (-239) 97 8192 :=
  ⟨(.split (.box (-479) 193 16384) (.split (.box (-959) 389 32768) (.box (-959) 391 32768) (.box (-957) 389 32768) (.box (-957) 391 32768)) (.box (-477) 193 16384) (.box (-477) 195 16384)),by decide +kernel⟩

private theorem part5n285 : Verified (leaf row5 295000 480000 889000) (-239) 99 8192 :=
  ⟨(.split (.split (.box (-959) 393 32768) (.box (-959) 395 32768) (.box (-957) 393 32768) (.box (-957) 395 32768)) (.box (-479) 199 16384) (.box (-477) 197 16384) (.box (-477) 199 16384)),by decide +kernel⟩

private theorem part5n286 : Verified (leaf row5 295000 480000 889000) (-237) 97 8192 :=
  ⟨(.split (.box (-475) 193 16384) (.box (-475) 195 16384) (.box (-473) 193 16384) (.box (-473) 195 16384)),by decide +kernel⟩

private theorem part5n287 : Verified (leaf row5 295000 480000 889000) (-237) 99 8192 :=
  ⟨(.split (.box (-475) 197 16384) (.box (-475) 199 16384) (.box (-473) 197 16384) (.box (-473) 199 16384)),by decide +kernel⟩

private theorem part5n283 : Verified (leaf row5 295000 480000 889000) (-119) 49 4096 :=
  branch (-119) 49 4096 part5n284 part5n285 part5n286 part5n287

private theorem part5n288 : Verified (leaf row5 295000 480000 889000) (-119) 51 4096 :=
  ⟨(.split (.box (-239) 101 8192) (.box (-239) 103 8192) (.box (-237) 101 8192) (.box (-237) 103 8192)),by decide +kernel⟩

private theorem part5n289 : Verified (leaf row5 295000 480000 889000) (-117) 49 4096 :=
  ⟨(.split (.box (-235) 97 8192) (.box (-235) 99 8192) (.box (-233) 97 8192) (.box (-233) 99 8192)),by decide +kernel⟩

private theorem part5n290 : Verified (leaf row5 295000 480000 889000) (-117) 51 4096 :=
  ⟨(.box (-117) 51 4096),by decide +kernel⟩

private theorem part5n282 : Verified (leaf row5 295000 480000 889000) (-59) 25 2048 :=
  branch (-59) 25 2048 part5n283 part5n288 part5n289 part5n290

private theorem part5n291 : Verified (leaf row5 295000 480000 889000) (-59) 27 2048 :=
  ⟨(.split (.box (-119) 53 4096) (.box (-119) 55 4096) (.box (-117) 53 4096) (.box (-117) 55 4096)),by decide +kernel⟩

private theorem part5n292 : Verified (leaf row5 295000 480000 889000) (-57) 25 2048 :=
  ⟨(.split (.box (-115) 49 4096) (.box (-115) 51 4096) (.box (-113) 49 4096) (.box (-113) 51 4096)),by decide +kernel⟩

private theorem part5n293 : Verified (leaf row5 295000 480000 889000) (-57) 27 2048 :=
  ⟨(.box (-57) 27 2048),by decide +kernel⟩

private theorem part5n281 : Verified (leaf row5 295000 480000 889000) (-29) 13 1024 :=
  branch (-29) 13 1024 part5n282 part5n291 part5n292 part5n293

private theorem part5n294 : Verified (leaf row5 295000 480000 889000) (-29) 15 1024 :=
  ⟨(.split (.box (-59) 29 2048) (.box (-59) 31 2048) (.box (-57) 29 2048) (.box (-57) 31 2048)),by decide +kernel⟩

private theorem part5n230 : Verified (leaf row5 295000 480000 889000) (-15) 7 512 :=
  branch (-15) 7 512 part5n231 part5n280 part5n281 part5n294

private theorem part5n295 : Verified (leaf row5 295000 480000 889000) (-13) 5 512 :=
  ⟨(.split (.split (.box (-55) 17 2048) (.box (-55) 19 2048) (.box (-53) 17 2048) (.box (-53) 19 2048)) (.split (.box (-55) 21 2048) (.box (-55) 23 2048) (.box (-53) 21 2048) (.box (-53) 23 2048)) (.box (-25) 9 1024) (.box (-25) 11 1024)),by decide +kernel⟩

private theorem part5n296 : Verified (leaf row5 295000 480000 889000) (-13) 7 512 :=
  ⟨(.split (.split (.box (-55) 25 2048) (.box (-55) 27 2048) (.box (-53) 25 2048) (.box (-53) 27 2048)) (.box (-27) 15 1024) (.box (-25) 13 1024) (.box (-25) 15 1024)),by decide +kernel⟩

private theorem part5n216 : Verified (leaf row5 295000 480000 889000) (-7) 3 256 :=
  branch (-7) 3 256 part5n217 part5n230 part5n295 part5n296

private theorem part5n297 : Verified (leaf row5 295000 480000 889000) (-5) 1 256 :=
  ⟨(.split (.split (.box (-23) 1 1024) (.box (-23) 3 1024) (.box (-21) 1 1024) (.box (-21) 3 1024)) (.split (.box (-23) 5 1024) (.box (-23) 7 1024) (.box (-21) 5 1024) (.box (-21) 7 1024)) (.box (-9) 1 512) (.box (-9) 3 512)),by decide +kernel⟩

private theorem part5n298 : Verified (leaf row5 295000 480000 889000) (-5) 3 256 :=
  ⟨(.split (.split (.box (-23) 9 1024) (.box (-23) 11 1024) (.box (-21) 9 1024) (.box (-21) 11 1024)) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512)),by decide +kernel⟩

private theorem part5n214 : Verified (leaf row5 295000 480000 889000) (-3) 1 128 :=
  branch (-3) 1 128 part5n215 part5n216 part5n297 part5n298

private theorem part5n299 : Verified (leaf row5 295000 480000 889000) (-3) 3 128 :=
  ⟨(.split (.split (.split (.box (-31) 17 1024) (.box (-31) 19 1024) (.box (-29) 17 1024) (.box (-29) 19 1024)) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)) (.box (-7) 7 256) (.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)) (.box (-5) 7 256)),by decide +kernel⟩

private theorem part5n301 : Verified (leaf row5 295000 480000 889000) (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.box (-7) 3 512) (.box (-5) 1 512) (.box (-5) 3 512)),by decide +kernel⟩

private theorem part5n302 : Verified (leaf row5 295000 480000 889000) (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem part5n304 : Verified (leaf row5 295000 480000 889000) (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem part5n305 : Verified (leaf row5 295000 480000 889000) (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem part5n307 : Verified (leaf row5 295000 480000 889000) (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.split (.box (-19) 1 8192) (.box (-19) 3 8192) (.box (-17) 1 8192) (.box (-17) 3 8192)) (.box (-9) 3 4096)) (.split (.box (-11) 5 4096) (.box (-11) 7 4096) (.box (-9) 5 4096) (.box (-9) 7 4096))),by decide +kernel⟩

private theorem part5n308 : Verified (leaf row5 295000 480000 889000) (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem part5n312 : Verified (leaf row5 295000 480000 889000) (-15) 1 8192 :=
  ⟨(.split (.box (-31) 1 16384) (.box (-31) 3 16384) (.box (-29) 1 16384) (.box (-29) 3 16384)),by decide +kernel⟩

private theorem part5n313 : Verified (leaf row5 295000 480000 889000) (-15) 3 8192 :=
  ⟨(.box (-15) 3 8192),by decide +kernel⟩

private theorem part5n314 : Verified (leaf row5 295000 480000 889000) (-13) 1 8192 :=
  ⟨(.split (.box (-27) 1 16384) (.box (-27) 3 16384) (.split (.box (-51) 1 32768) (.box (-51) 3 32768) (.box (-49) 1 32768) (.box (-49) 3 32768)) (.split (.box (-51) 5 32768) (.box (-51) 7 32768) (.box (-49) 5 32768) (.box (-49) 7 32768))),by decide +kernel⟩

private theorem part5n315 : Verified (leaf row5 295000 480000 889000) (-13) 3 8192 :=
  ⟨(.split (.box (-27) 5 16384) (.box (-27) 7 16384) (.box (-25) 5 16384) (.box (-25) 7 16384)),by decide +kernel⟩

private theorem part5n311 : Verified (leaf row5 295000 480000 889000) (-7) 1 4096 :=
  branch (-7) 1 4096 part5n312 part5n313 part5n314 part5n315

private theorem part5n316 : Verified (leaf row5 295000 480000 889000) (-7) 3 4096 :=
  ⟨(.split (.box (-15) 5 8192) (.box (-15) 7 8192) (.split (.box (-27) 9 16384) (.box (-27) 11 16384) (.box (-25) 9 16384) (.box (-25) 11 16384)) (.box (-13) 7 8192)),by decide +kernel⟩

private theorem part5n318 : Verified (leaf row5 295000 480000 889000) (-11) 1 8192 :=
  ⟨(.split (.split (.box (-47) 1 32768) (.box (-47) 3 32768) (.box (-45) 1 32768) (.box (-45) 3 32768)) (.box (-23) 3 16384) (.box (-21) 1 16384) (.split (.box (-43) 5 32768) (.box (-43) 7 32768) (.box (-41) 5 32768) (.box (-41) 7 32768))),by decide +kernel⟩

private theorem part5n319 : Verified (leaf row5 295000 480000 889000) (-11) 3 8192 :=
  ⟨(.split (.split (.box (-47) 9 32768) (.box (-47) 11 32768) (.box (-45) 9 32768) (.box (-45) 11 32768)) (.split (.box (-47) 13 32768) (.box (-47) 15 32768) (.box (-45) 13 32768) (.box (-45) 15 32768)) (.split (.box (-43) 9 32768) (.box (-43) 11 32768) (.box (-41) 9 32768) (.box (-41) 11 32768)) (.box (-21) 7 16384)),by decide +kernel⟩

private theorem part5n320 : Verified (leaf row5 295000 480000 889000) (-9) 1 8192 :=
  ⟨(.split (.box (-19) 1 16384) (.box (-19) 3 16384) (.box (-17) 1 16384) (.box (-17) 3 16384)),by decide +kernel⟩

private theorem part5n321 : Verified (leaf row5 295000 480000 889000) (-9) 3 8192 :=
  ⟨(.split (.box (-19) 5 16384) (.split (.box (-39) 13 32768) (.box (-39) 15 32768) (.box (-37) 13 32768) (.box (-37) 15 32768)) (.box (-17) 5 16384) (.box (-17) 7 16384)),by decide +kernel⟩

private theorem part5n317 : Verified (leaf row5 295000 480000 889000) (-5) 1 4096 :=
  branch (-5) 1 4096 part5n318 part5n319 part5n320 part5n321

private theorem part5n323 : Verified (leaf row5 295000 480000 889000) (-11) 5 8192 :=
  ⟨(.split (.box (-23) 9 16384) (.box (-23) 11 16384) (.split (.box (-43) 17 32768) (.box (-43) 19 32768) (.box (-41) 17 32768) (.box (-41) 19 32768)) (.split (.box (-43) 21 32768) (.box (-43) 23 32768) (.box (-41) 21 32768) (.box (-41) 23 32768))),by decide +kernel⟩

private theorem part5n324 : Verified (leaf row5 295000 480000 889000) (-11) 7 8192 :=
  ⟨(.split (.box (-23) 13 16384) (.box (-23) 15 16384) (.split (.box (-43) 25 32768) (.box (-43) 27 32768) (.box (-41) 25 32768) (.box (-41) 27 32768)) (.box (-21) 15 16384)),by decide +kernel⟩

private theorem part5n325 : Verified (leaf row5 295000 480000 889000) (-9) 5 8192 :=
  ⟨(.split (.split (.box (-39) 17 32768) (.box (-39) 19 32768) (.box (-37) 17 32768) (.box (-37) 19 32768)) (.split (.box (-39) 21 32768) (.box (-39) 23 32768) (.box (-37) 21 32768) (.box (-37) 23 32768)) (.box (-17) 9 16384) (.split (.box (-35) 21 32768) (.box (-35) 23 32768) (.box (-33) 21 32768) (.box (-33) 23 32768))),by decide +kernel⟩

private theorem part5n327 : Verified (leaf row5 295000 480000 889000) (-19) 13 16384 :=
  ⟨(.split (.box (-39) 25 32768) (.box (-39) 27 32768) (.box (-37) 25 32768) (.box (-37) 27 32768)),by decide +kernel⟩

private theorem part5n328 : Verified (leaf row5 295000 480000 889000) (-19) 15 16384 :=
  ⟨(.split (.box (-39) 29 32768) (.box (-39) 31 32768) (.split (.box (-75) 57 65536) (.box (-75) 59 65536) (.box (-73) 57 65536) (.box (-73) 59 65536)) (.box (-37) 31 32768)),by decide +kernel⟩

private theorem part5n329 : Verified (leaf row5 295000 480000 889000) (-17) 13 16384 :=
  ⟨(.split (.box (-35) 25 32768) (.split (.box (-71) 53 65536) (.box (-71) 55 65536) (.box (-69) 53 65536) (.box (-69) 55 65536)) (.box (-33) 25 32768) (.box (-33) 27 32768)),by decide +kernel⟩

private theorem part5n330 : Verified (leaf row5 295000 480000 889000) (-17) 15 16384 :=
  ⟨(.split (.box (-35) 29 32768) (.split (.box (-71) 61 65536) (.box (-71) 63 65536) (.box (-69) 61 65536) (.box (-69) 63 65536)) (.split (.box (-67) 57 65536) (.box (-67) 59 65536) (.box (-65) 57 65536) (.box (-65) 59 65536)) (.split (.box (-67) 61 65536) (.box (-67) 63 65536) (.box (-65) 61 65536) (.box (-65) 63 65536))),by decide +kernel⟩

private theorem part5n326 : Verified (leaf row5 295000 480000 889000) (-9) 7 8192 :=
  branch (-9) 7 8192 part5n327 part5n328 part5n329 part5n330

private theorem part5n322 : Verified (leaf row5 295000 480000 889000) (-5) 3 4096 :=
  branch (-5) 3 4096 part5n323 part5n324 part5n325 part5n326

private theorem part5n310 : Verified (leaf row5 295000 480000 889000) (-3) 1 2048 :=
  branch (-3) 1 2048 part5n311 part5n316 part5n317 part5n322

private theorem part5n332 : Verified (leaf row5 295000 480000 889000) (-7) 5 4096 :=
  ⟨(.split (.box (-15) 9 8192) (.box (-15) 11 8192) (.box (-13) 9 8192) (.box (-13) 11 8192)),by decide +kernel⟩

private theorem part5n333 : Verified (leaf row5 295000 480000 889000) (-7) 7 4096 :=
  ⟨(.box (-7) 7 4096),by decide +kernel⟩

private theorem part5n335 : Verified (leaf row5 295000 480000 889000) (-11) 9 8192 :=
  ⟨(.split (.box (-23) 17 16384) (.box (-23) 19 16384) (.box (-21) 17 16384) (.box (-21) 19 16384)),by decide +kernel⟩

private theorem part5n336 : Verified (leaf row5 295000 480000 889000) (-11) 11 8192 :=
  ⟨(.box (-11) 11 8192),by decide +kernel⟩

private theorem part5n338 : Verified (leaf row5 295000 480000 889000) (-19) 17 16384 :=
  ⟨(.split (.box (-39) 33 32768) (.box (-39) 35 32768) (.box (-37) 33 32768) (.box (-37) 35 32768)),by decide +kernel⟩

private theorem part5n339 : Verified (leaf row5 295000 480000 889000) (-19) 19 16384 :=
  ⟨(.box (-19) 19 16384),by decide +kernel⟩

private theorem part5n341 : Verified (leaf row5 295000 480000 889000) (-35) 33 32768 :=
  ⟨(.split (.box (-71) 65 65536) (.box (-71) 67 65536) (.box (-69) 65 65536) (.box (-69) 67 65536)),by decide +kernel⟩

private theorem part5n342 : Verified (leaf row5 295000 480000 889000) (-35) 35 32768 :=
  ⟨(.split (.box (-71) 69 65536) (.box (-71) 71 65536) (.box (-69) 69 65536) (.box (-69) 71 65536)),by decide +kernel⟩

private theorem part5n343 : Verified (leaf row5 295000 480000 889000) (-33) 33 32768 :=
  ⟨(.split (.box (-67) 65 65536) (.box (-67) 67 65536) (.box (-65) 65 65536) (.box (-65) 67 65536)),by decide +kernel⟩

private theorem part5n344 : Verified (leaf row5 295000 480000 889000) (-33) 35 32768 :=
  ⟨(.split (.box (-67) 69 65536) (.box (-67) 71 65536) (.box (-65) 69 65536) (.box (-65) 71 65536)),by decide +kernel⟩

private theorem part5n340 : Verified (leaf row5 295000 480000 889000) (-17) 17 16384 :=
  branch (-17) 17 16384 part5n341 part5n342 part5n343 part5n344

private theorem part5n345 : Verified (leaf row5 295000 480000 889000) (-17) 19 16384 :=
  ⟨(.split (.box (-35) 37 32768) (.box (-35) 39 32768) (.split (.box (-67) 73 65536) (.box (-67) 75 65536) (.box (-65) 73 65536) (.box (-65) 75 65536)) (.split (.box (-67) 77 65536) (.box (-67) 79 65536) (.box (-65) 77 65536) (.box (-65) 79 65536))),by decide +kernel⟩

private theorem part5n337 : Verified (leaf row5 295000 480000 889000) (-9) 9 8192 :=
  branch (-9) 9 8192 part5n338 part5n339 part5n340 part5n345

private theorem part5n346 : Verified (leaf row5 295000 480000 889000) (-9) 11 8192 :=
  ⟨(.split (.box (-19) 21 16384) (.box (-19) 23 16384) (.split (.box (-35) 41 32768) (.box (-35) 43 32768) (.split (.box (-67) 81 65536) (.box (-67) 83 65536) (.box (-65) 81 65536) (.box (-65) 83 65536)) (.box (-33) 43 32768)) (.split (.box (-35) 45 32768) (.box (-35) 47 32768) (.box (-33) 45 32768) (.box (-33) 47 32768))),by decide +kernel⟩

private theorem part5n334 : Verified (leaf row5 295000 480000 889000) (-5) 5 4096 :=
  branch (-5) 5 4096 part5n335 part5n336 part5n337 part5n346

private theorem part5n347 : Verified (leaf row5 295000 480000 889000) (-5) 7 4096 :=
  ⟨(.split (.box (-11) 13 8192) (.box (-11) 15 8192) (.split (.box (-19) 25 16384) (.box (-19) 27 16384) (.box (-17) 25 16384) (.box (-17) 27 16384)) (.box (-9) 15 8192)),by decide +kernel⟩

private theorem part5n331 : Verified (leaf row5 295000 480000 889000) (-3) 3 2048 :=
  branch (-3) 3 2048 part5n332 part5n333 part5n334 part5n347

private theorem part5n349 : Verified (leaf row5 295000 480000 889000) (-3) 1 4096 :=
  ⟨(.split (.box (-7) 1 8192) (.box (-7) 3 8192) (.box (-5) 1 8192) (.box (-5) 3 8192)),by decide +kernel⟩

private theorem part5n350 : Verified (leaf row5 295000 480000 889000) (-3) 3 4096 :=
  ⟨(.split (.split (.box (-15) 9 16384) (.box (-15) 11 16384) (.box (-13) 9 16384) (.box (-13) 11 16384)) (.split (.box (-15) 13 16384) (.split (.box (-31) 29 32768) (.box (-31) 31 32768) (.box (-29) 29 32768) (.box (-29) 31 32768)) (.box (-13) 13 16384) (.box (-13) 15 16384)) (.box (-5) 5 8192) (.box (-5) 7 8192)),by decide +kernel⟩

private theorem part5n351 : Verified (leaf row5 295000 480000 889000) (-1) 1 4096 :=
  ⟨(.box (-1) 1 4096),by decide +kernel⟩

private theorem part5n352 : Verified (leaf row5 295000 480000 889000) (-1) 3 4096 :=
  ⟨(.box (-1) 3 4096),by decide +kernel⟩

private theorem part5n348 : Verified (leaf row5 295000 480000 889000) (-1) 1 2048 :=
  branch (-1) 1 2048 part5n349 part5n350 part5n351 part5n352

private theorem part5n356 : Verified (leaf row5 295000 480000 889000) (-15) 17 16384 :=
  ⟨(.split (.split (.box (-63) 65 65536) (.box (-63) 67 65536) (.box (-61) 65 65536) (.box (-61) 67 65536)) (.split (.box (-63) 69 65536) (.box (-63) 71 65536) (.box (-61) 69 65536) (.box (-61) 71 65536)) (.box (-29) 33 32768) (.box (-29) 35 32768)),by decide +kernel⟩

private theorem part5n357 : Verified (leaf row5 295000 480000 889000) (-15) 19 16384 :=
  ⟨(.split (.split (.box (-63) 73 65536) (.box (-63) 75 65536) (.box (-61) 73 65536) (.box (-61) 75 65536)) (.split (.box (-63) 77 65536) (.box (-63) 79 65536) (.box (-61) 77 65536) (.box (-61) 79 65536)) (.box (-29) 37 32768) (.split (.box (-59) 77 65536) (.box (-59) 79 65536) (.box (-57) 77 65536) (.box (-57) 79 65536))),by decide +kernel⟩

private theorem part5n358 : Verified (leaf row5 295000 480000 889000) (-13) 17 16384 :=
  ⟨(.box (-13) 17 16384),by decide +kernel⟩

private theorem part5n359 : Verified (leaf row5 295000 480000 889000) (-13) 19 16384 :=
  ⟨(.split (.box (-27) 37 32768) (.box (-27) 39 32768) (.box (-25) 37 32768) (.box (-25) 39 32768)),by decide +kernel⟩

private theorem part5n355 : Verified (leaf row5 295000 480000 889000) (-7) 9 8192 :=
  branch (-7) 9 8192 part5n356 part5n357 part5n358 part5n359

private theorem part5n362 : Verified (leaf row5 295000 480000 889000) (-31) 41 32768 :=
  ⟨(.split (.box (-63) 81 65536) (.box (-63) 83 65536) (.box (-61) 81 65536) (.box (-61) 83 65536)),by decide +kernel⟩

private theorem part5n363 : Verified (leaf row5 295000 480000 889000) (-31) 43 32768 :=
  ⟨(.split (.box (-63) 85 65536) (.box (-63) 87 65536) (.box (-61) 85 65536) (.box (-61) 87 65536)),by decide +kernel⟩

private theorem part5n364 : Verified (leaf row5 295000 480000 889000) (-29) 41 32768 :=
  ⟨(.split (.box (-59) 81 65536) (.box (-59) 83 65536) (.box (-57) 81 65536) (.box (-57) 83 65536)),by decide +kernel⟩

private theorem part5n365 : Verified (leaf row5 295000 480000 889000) (-29) 43 32768 :=
  ⟨(.split (.box (-59) 85 65536) (.box (-59) 87 65536) (.box (-57) 85 65536) (.box (-57) 87 65536)),by decide +kernel⟩

private theorem part5n361 : Verified (leaf row5 295000 480000 889000) (-15) 21 16384 :=
  branch (-15) 21 16384 part5n362 part5n363 part5n364 part5n365

private theorem part5n366 : Verified (leaf row5 295000 480000 889000) (-15) 23 16384 :=
  ⟨(.split (.split (.box (-63) 89 65536) (.box (-63) 91 65536) (.box (-61) 89 65536) (.box (-61) 91 65536)) (.box (-31) 47 32768) (.split (.box (-59) 89 65536) (.box (-59) 91 65536) (.box (-57) 89 65536) (.box (-57) 91 65536)) (.split (.box (-59) 93 65536) (.box (-59) 95 65536) (.box (-57) 93 65536) (.box (-57) 95 65536))),by decide +kernel⟩

private theorem part5n367 : Verified (leaf row5 295000 480000 889000) (-13) 21 16384 :=
  ⟨(.split (.box (-27) 41 32768) (.split (.box (-55) 85 65536) (.box (-55) 87 65536) (.box (-53) 85 65536) (.box (-53) 87 65536)) (.box (-25) 41 32768) (.box (-25) 43 32768)),by decide +kernel⟩

private theorem part5n368 : Verified (leaf row5 295000 480000 889000) (-13) 23 16384 :=
  ⟨(.split (.split (.box (-55) 89 65536) (.box (-55) 91 65536) (.box (-53) 89 65536) (.box (-53) 91 65536)) (.split (.box (-55) 93 65536) (.box (-55) 95 65536) (.box (-53) 93 65536) (.box (-53) 95 65536)) (.box (-25) 45 32768) (.box (-25) 47 32768)),by decide +kernel⟩

private theorem part5n360 : Verified (leaf row5 295000 480000 889000) (-7) 11 8192 :=
  branch (-7) 11 8192 part5n361 part5n366 part5n367 part5n368

private theorem part5n369 : Verified (leaf row5 295000 480000 889000) (-5) 9 8192 :=
  ⟨(.split (.box (-11) 17 16384) (.box (-11) 19 16384) (.box (-9) 17 16384) (.box (-9) 19 16384)),by decide +kernel⟩

private theorem part5n370 : Verified (leaf row5 295000 480000 889000) (-5) 11 8192 :=
  ⟨(.split (.box (-11) 21 16384) (.box (-11) 23 16384) (.box (-9) 21 16384) (.box (-9) 23 16384)),by decide +kernel⟩

private theorem part5n354 : Verified (leaf row5 295000 480000 889000) (-3) 5 4096 :=
  branch (-3) 5 4096 part5n355 part5n360 part5n369 part5n370

private theorem part5n373 : Verified (leaf row5 295000 480000 889000) (-15) 25 16384 :=
  ⟨(.split (.box (-31) 49 32768) (.box (-31) 51 32768) (.split (.box (-59) 97 65536) (.box (-59) 99 65536) (.box (-57) 97 65536) (.box (-57) 99 65536)) (.box (-29) 51 32768)),by decide +kernel⟩

private theorem part5n374 : Verified (leaf row5 295000 480000 889000) (-15) 27 16384 :=
  ⟨(.split (.box (-31) 53 32768) (.box (-31) 55 32768) (.box (-29) 53 32768) (.box (-29) 55 32768)),by decide +kernel⟩

private theorem part5n375 : Verified (leaf row5 295000 480000 889000) (-13) 25 16384 :=
  ⟨(.split (.box (-27) 49 32768) (.box (-27) 51 32768) (.box (-25) 49 32768) (.box (-25) 51 32768)),by decide +kernel⟩

private theorem part5n376 : Verified (leaf row5 295000 480000 889000) (-13) 27 16384 :=
  ⟨(.split (.box (-27) 53 32768) (.box (-27) 55 32768) (.box (-25) 53 32768) (.box (-25) 55 32768)),by decide +kernel⟩

private theorem part5n372 : Verified (leaf row5 295000 480000 889000) (-7) 13 8192 :=
  branch (-7) 13 8192 part5n373 part5n374 part5n375 part5n376

private theorem part5n377 : Verified (leaf row5 295000 480000 889000) (-7) 15 8192 :=
  ⟨(.split (.box (-15) 29 16384) (.box (-15) 31 16384) (.split (.box (-27) 57 32768) (.box (-27) 59 32768) (.box (-25) 57 32768) (.box (-25) 59 32768)) (.split (.box (-27) 61 32768) (.box (-27) 63 32768) (.box (-25) 61 32768) (.box (-25) 63 32768))),by decide +kernel⟩

private theorem part5n378 : Verified (leaf row5 295000 480000 889000) (-5) 13 8192 :=
  ⟨(.split (.split (.box (-23) 49 32768) (.box (-23) 51 32768) (.box (-21) 49 32768) (.box (-21) 51 32768)) (.split (.box (-23) 53 32768) (.box (-23) 55 32768) (.box (-21) 53 32768) (.box (-21) 55 32768)) (.box (-9) 25 16384) (.box (-9) 27 16384)),by decide +kernel⟩

private theorem part5n379 : Verified (leaf row5 295000 480000 889000) (-5) 15 8192 :=
  ⟨(.split (.split (.box (-23) 57 32768) (.box (-23) 59 32768) (.box (-21) 57 32768) (.box (-21) 59 32768)) (.box (-11) 31 16384) (.box (-9) 29 16384) (.box (-9) 31 16384)),by decide +kernel⟩

private theorem part5n371 : Verified (leaf row5 295000 480000 889000) (-3) 7 4096 :=
  branch (-3) 7 4096 part5n372 part5n377 part5n378 part5n379

private theorem part5n380 : Verified (leaf row5 295000 480000 889000) (-1) 5 4096 :=
  ⟨(.split (.box (-3) 9 8192) (.box (-3) 11 8192) (.box (-1) 9 8192) (.box (-1) 11 8192)),by decide +kernel⟩

private theorem part5n381 : Verified (leaf row5 295000 480000 889000) (-1) 7 4096 :=
  ⟨(.split (.box (-3) 13 8192) (.box (-3) 15 8192) (.box (-1) 13 8192) (.box (-1) 15 8192)),by decide +kernel⟩

private theorem part5n353 : Verified (leaf row5 295000 480000 889000) (-1) 3 2048 :=
  branch (-1) 3 2048 part5n354 part5n371 part5n380 part5n381

private theorem part5n309 : Verified (leaf row5 295000 480000 889000) (-1) 1 1024 :=
  branch (-1) 1 1024 part5n310 part5n331 part5n348 part5n353

private theorem part5n383 : Verified (leaf row5 295000 480000 889000) (-3) 5 2048 :=
  ⟨(.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.split (.box (-11) 17 8192) (.box (-11) 19 8192) (.box (-9) 17 8192) (.box (-9) 19 8192)) (.box (-5) 11 4096)),by decide +kernel⟩

private theorem part5n384 : Verified (leaf row5 295000 480000 889000) (-3) 7 2048 :=
  ⟨(.split (.box (-7) 13 4096) (.box (-7) 15 4096) (.box (-5) 13 4096) (.box (-5) 15 4096)),by decide +kernel⟩

private theorem part5n387 : Verified (leaf row5 295000 480000 889000) (-7) 17 8192 :=
  ⟨(.split (.box (-15) 33 16384) (.box (-15) 35 16384) (.box (-13) 33 16384) (.box (-13) 35 16384)),by decide +kernel⟩

private theorem part5n388 : Verified (leaf row5 295000 480000 889000) (-7) 19 8192 :=
  ⟨(.split (.box (-15) 37 16384) (.box (-15) 39 16384) (.box (-13) 37 16384) (.box (-13) 39 16384)),by decide +kernel⟩

private theorem part5n389 : Verified (leaf row5 295000 480000 889000) (-5) 17 8192 :=
  ⟨(.split (.box (-11) 33 16384) (.box (-11) 35 16384) (.box (-9) 33 16384) (.box (-9) 35 16384)),by decide +kernel⟩

private theorem part5n390 : Verified (leaf row5 295000 480000 889000) (-5) 19 8192 :=
  ⟨(.split (.box (-11) 37 16384) (.box (-11) 39 16384) (.box (-9) 37 16384) (.box (-9) 39 16384)),by decide +kernel⟩

private theorem part5n386 : Verified (leaf row5 295000 480000 889000) (-3) 9 4096 :=
  branch (-3) 9 4096 part5n387 part5n388 part5n389 part5n390

private theorem part5n391 : Verified (leaf row5 295000 480000 889000) (-3) 11 4096 :=
  ⟨(.split (.box (-7) 21 8192) (.box (-7) 23 8192) (.box (-5) 21 8192) (.box (-5) 23 8192)),by decide +kernel⟩

private theorem part5n392 : Verified (leaf row5 295000 480000 889000) (-1) 9 4096 :=
  ⟨(.split (.split (.box (-7) 33 16384) (.box (-7) 35 16384) (.box (-5) 33 16384) (.box (-5) 35 16384)) (.box (-3) 19 8192) (.box (-1) 17 8192) (.box (-1) 19 8192)),by decide +kernel⟩

private theorem part5n393 : Verified (leaf row5 295000 480000 889000) (-1) 11 4096 :=
  ⟨(.split (.box (-3) 21 8192) (.box (-3) 23 8192) (.box (-1) 21 8192) (.box (-1) 23 8192)),by decide +kernel⟩

private theorem part5n385 : Verified (leaf row5 295000 480000 889000) (-1) 5 2048 :=
  branch (-1) 5 2048 part5n386 part5n391 part5n392 part5n393

private theorem part5n394 : Verified (leaf row5 295000 480000 889000) (-1) 7 2048 :=
  ⟨(.split (.split (.box (-7) 25 8192) (.box (-7) 27 8192) (.box (-5) 25 8192) (.box (-5) 27 8192)) (.box (-3) 15 4096) (.split (.box (-3) 25 8192) (.box (-3) 27 8192) (.box (-1) 25 8192) (.box (-1) 27 8192)) (.box (-1) 15 4096)),by decide +kernel⟩

private theorem part5n382 : Verified (leaf row5 295000 480000 889000) (-1) 3 1024 :=
  branch (-1) 3 1024 part5n383 part5n384 part5n385 part5n394

private theorem part5n306 : Verified (leaf row5 295000 480000 889000) (-1) 1 512 :=
  branch (-1) 1 512 part5n307 part5n308 part5n309 part5n382

private theorem part5n396 : Verified (leaf row5 295000 480000 889000) (-3) 5 1024 :=
  ⟨(.box (-3) 5 1024),by decide +kernel⟩

private theorem part5n397 : Verified (leaf row5 295000 480000 889000) (-3) 7 1024 :=
  ⟨(.box (-3) 7 1024),by decide +kernel⟩

private theorem part5n398 : Verified (leaf row5 295000 480000 889000) (-1) 5 1024 :=
  ⟨(.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.split (.box (-3) 21 4096) (.box (-3) 23 4096) (.box (-1) 21 4096) (.box (-1) 23 4096))),by decide +kernel⟩

private theorem part5n399 : Verified (leaf row5 295000 480000 889000) (-1) 7 1024 :=
  ⟨(.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048)),by decide +kernel⟩

private theorem part5n395 : Verified (leaf row5 295000 480000 889000) (-1) 3 512 :=
  branch (-1) 3 512 part5n396 part5n397 part5n398 part5n399

private theorem part5n303 : Verified (leaf row5 295000 480000 889000) (-1) 1 256 :=
  branch (-1) 1 256 part5n304 part5n305 part5n306 part5n395

private theorem part5n400 : Verified (leaf row5 295000 480000 889000) (-1) 3 256 :=
  ⟨(.split (.box (-3) 5 512) (.box (-3) 7 512) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem part5n300 : Verified (leaf row5 295000 480000 889000) (-1) 1 128 :=
  branch (-1) 1 128 part5n301 part5n302 part5n303 part5n400

private theorem part5n402 : Verified (leaf row5 295000 480000 889000) (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem part5n403 : Verified (leaf row5 295000 480000 889000) (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem part5n404 : Verified (leaf row5 295000 480000 889000) (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.box (-1) 21 1024) (.box (-1) 23 1024))),by decide +kernel⟩

private theorem part5n405 : Verified (leaf row5 295000 480000 889000) (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.split (.box (-3) 61 2048) (.box (-3) 63 2048) (.box (-1) 61 2048) (.box (-1) 63 2048)))),by decide +kernel⟩

private theorem part5n401 : Verified (leaf row5 295000 480000 889000) (-1) 3 128 :=
  branch (-1) 3 128 part5n402 part5n403 part5n404 part5n405

private theorem part5n213 : Verified (leaf row5 295000 480000 889000) (-1) 1 64 :=
  branch (-1) 1 64 part5n214 part5n299 part5n300 part5n401

private theorem part5n407 : Verified (leaf row5 295000 480000 889000) (-3) 5 128 :=
  ⟨(.split (.box (-7) 9 256) (.box (-7) 11 256) (.box (-5) 9 256) (.box (-5) 11 256)),by decide +kernel⟩

private theorem part5n408 : Verified (leaf row5 295000 480000 889000) (-3) 7 128 :=
  ⟨(.split (.box (-7) 13 256) (.box (-7) 15 256) (.box (-5) 13 256) (.box (-5) 15 256)),by decide +kernel⟩

private theorem part5n410 : Verified (leaf row5 295000 480000 889000) (-3) 9 256 :=
  ⟨(.split (.box (-7) 17 512) (.box (-7) 19 512) (.box (-5) 17 512) (.box (-5) 19 512)),by decide +kernel⟩

private theorem part5n411 : Verified (leaf row5 295000 480000 889000) (-3) 11 256 :=
  ⟨(.split (.box (-7) 21 512) (.box (-7) 23 512) (.box (-5) 21 512) (.box (-5) 23 512)),by decide +kernel⟩

private theorem part5n413 : Verified (leaf row5 295000 480000 889000) (-3) 17 512 :=
  ⟨(.split (.box (-7) 33 1024) (.box (-7) 35 1024) (.box (-5) 33 1024) (.box (-5) 35 1024)),by decide +kernel⟩

private theorem part5n414 : Verified (leaf row5 295000 480000 889000) (-3) 19 512 :=
  ⟨(.split (.box (-7) 37 1024) (.box (-7) 39 1024) (.box (-5) 37 1024) (.box (-5) 39 1024)),by decide +kernel⟩

private theorem part5n416 : Verified (leaf row5 295000 480000 889000) (-3) 33 1024 :=
  ⟨(.split (.box (-7) 65 2048) (.box (-7) 67 2048) (.box (-5) 65 2048) (.box (-5) 67 2048)),by decide +kernel⟩

private theorem part5n417 : Verified (leaf row5 295000 480000 889000) (-3) 35 1024 :=
  ⟨(.split (.box (-7) 69 2048) (.box (-7) 71 2048) (.box (-5) 69 2048) (.box (-5) 71 2048)),by decide +kernel⟩

private theorem part5n418 : Verified (leaf row5 295000 480000 889000) (-1) 33 1024 :=
  ⟨(.split (.box (-3) 65 2048) (.box (-3) 67 2048) (.box (-1) 65 2048) (.box (-1) 67 2048)),by decide +kernel⟩

private theorem part5n419 : Verified (leaf row5 295000 480000 889000) (-1) 35 1024 :=
  ⟨(.split (.box (-3) 69 2048) (.box (-3) 71 2048) (.box (-1) 69 2048) (.box (-1) 71 2048)),by decide +kernel⟩

private theorem part5n415 : Verified (leaf row5 295000 480000 889000) (-1) 17 512 :=
  branch (-1) 17 512 part5n416 part5n417 part5n418 part5n419

private theorem part5n421 : Verified (leaf row5 295000 480000 889000) (-3) 37 1024 :=
  ⟨(.split (.box (-7) 73 2048) (.box (-7) 75 2048) (.split (.box (-11) 145 4096) (.box (-11) 147 4096) (.box (-9) 145 4096) (.box (-9) 147 4096)) (.split (.box (-11) 149 4096) (.box (-11) 151 4096) (.box (-9) 149 4096) (.box (-9) 151 4096))),by decide +kernel⟩

private theorem part5n423 : Verified (leaf row5 295000 480000 889000) (-7) 77 2048 :=
  ⟨(.box (-7) 77 2048),by decide +kernel⟩

private theorem part5n424 : Verified (leaf row5 295000 480000 889000) (-7) 79 2048 :=
  ⟨(.box (-7) 79 2048),by decide +kernel⟩

private theorem part5n425 : Verified (leaf row5 295000 480000 889000) (-5) 77 2048 :=
  ⟨(.split (.box (-11) 153 4096) (.box (-11) 155 4096) (.split (.box (-19) 305 8192) (.box (-19) 307 8192) (.box (-17) 305 8192) (.box (-17) 307 8192)) (.split (.box (-19) 309 8192) (.box (-19) 311 8192) (.box (-17) 309 8192) (.box (-17) 311 8192))),by decide +kernel⟩

private theorem part5n426 : Verified (leaf row5 295000 480000 889000) (-5) 79 2048 :=
  ⟨(.split (.box (-11) 157 4096) (.box (-11) 159 4096) (.split (.box (-19) 313 8192) (.box (-19) 315 8192) (.box (-17) 313 8192) (.box (-17) 315 8192)) (.split (.box (-19) 317 8192) (.split (.box (-39) 637 16384) (.box (-39) 639 16384) (.box (-37) 637 16384) (.box (-37) 639 16384)) (.box (-17) 317 8192) (.box (-17) 319 8192))),by decide +kernel⟩

private theorem part5n422 : Verified (leaf row5 295000 480000 889000) (-3) 39 1024 :=
  branch (-3) 39 1024 part5n423 part5n424 part5n425 part5n426

private theorem part5n427 : Verified (leaf row5 295000 480000 889000) (-1) 37 1024 :=
  ⟨(.split (.split (.box (-7) 145 4096) (.box (-7) 147 4096) (.box (-5) 145 4096) (.box (-5) 147 4096)) (.split (.box (-7) 149 4096) (.box (-7) 151 4096) (.box (-5) 149 4096) (.box (-5) 151 4096)) (.box (-1) 73 2048) (.box (-1) 75 2048)),by decide +kernel⟩

private theorem part5n429 : Verified (leaf row5 295000 480000 889000) (-3) 77 2048 :=
  ⟨(.split (.split (.box (-15) 305 8192) (.box (-15) 307 8192) (.box (-13) 305 8192) (.box (-13) 307 8192)) (.split (.box (-15) 309 8192) (.box (-15) 311 8192) (.box (-13) 309 8192) (.box (-13) 311 8192)) (.box (-5) 153 4096) (.box (-5) 155 4096)),by decide +kernel⟩

private theorem part5n430 : Verified (leaf row5 295000 480000 889000) (-3) 79 2048 :=
  ⟨(.split (.split (.box (-15) 313 8192) (.box (-15) 315 8192) (.box (-13) 313 8192) (.box (-13) 315 8192)) (.split (.box (-15) 317 8192) (.box (-15) 319 8192) (.box (-13) 317 8192) (.box (-13) 319 8192)) (.box (-5) 157 4096) (.box (-5) 159 4096)),by decide +kernel⟩

private theorem part5n431 : Verified (leaf row5 295000 480000 889000) (-1) 77 2048 :=
  ⟨(.box (-1) 77 2048),by decide +kernel⟩

private theorem part5n432 : Verified (leaf row5 295000 480000 889000) (-1) 79 2048 :=
  ⟨(.box (-1) 79 2048),by decide +kernel⟩

private theorem part5n428 : Verified (leaf row5 295000 480000 889000) (-1) 39 1024 :=
  branch (-1) 39 1024 part5n429 part5n430 part5n431 part5n432

private theorem part5n420 : Verified (leaf row5 295000 480000 889000) (-1) 19 512 :=
  branch (-1) 19 512 part5n421 part5n422 part5n427 part5n428

private theorem part5n412 : Verified (leaf row5 295000 480000 889000) (-1) 9 256 :=
  branch (-1) 9 256 part5n413 part5n414 part5n415 part5n420

private theorem part5n434 : Verified (leaf row5 295000 480000 889000) (-3) 21 512 :=
  ⟨(.split (.box (-7) 41 1024) (.box (-7) 43 1024) (.box (-5) 41 1024) (.box (-5) 43 1024)),by decide +kernel⟩

private theorem part5n435 : Verified (leaf row5 295000 480000 889000) (-3) 23 512 :=
  ⟨(.split (.box (-7) 45 1024) (.box (-7) 47 1024) (.box (-5) 45 1024) (.box (-5) 47 1024)),by decide +kernel⟩

private theorem part5n438 : Verified (leaf row5 295000 480000 889000) (-7) 81 2048 :=
  ⟨(.box (-7) 81 2048),by decide +kernel⟩

private theorem part5n439 : Verified (leaf row5 295000 480000 889000) (-7) 83 2048 :=
  ⟨(.box (-7) 83 2048),by decide +kernel⟩

private theorem part5n441 : Verified (leaf row5 295000 480000 889000) (-11) 161 4096 :=
  ⟨(.split (.box (-23) 321 8192) (.box (-23) 323 8192) (.box (-21) 321 8192) (.box (-21) 323 8192)),by decide +kernel⟩

private theorem part5n442 : Verified (leaf row5 295000 480000 889000) (-11) 163 4096 :=
  ⟨(.split (.box (-23) 325 8192) (.box (-23) 327 8192) (.box (-21) 325 8192) (.box (-21) 327 8192)),by decide +kernel⟩

private theorem part5n444 : Verified (leaf row5 295000 480000 889000) (-19) 321 8192 :=
  ⟨(.split (.box (-39) 641 16384) (.box (-39) 643 16384) (.box (-37) 641 16384) (.box (-37) 643 16384)),by decide +kernel⟩

private theorem part5n445 : Verified (leaf row5 295000 480000 889000) (-19) 323 8192 :=
  ⟨(.split (.box (-39) 645 16384) (.box (-39) 647 16384) (.box (-37) 645 16384) (.split (.box (-75) 1293 32768) (.box (-75) 1295 32768) (.box (-73) 1293 32768) (.box (-73) 1295 32768))),by decide +kernel⟩

private theorem part5n446 : Verified (leaf row5 295000 480000 889000) (-17) 321 8192 :=
  ⟨(.split (.box (-35) 641 16384) (.box (-35) 643 16384) (.box (-33) 641 16384) (.box (-33) 643 16384)),by decide +kernel⟩

private theorem part5n447 : Verified (leaf row5 295000 480000 889000) (-17) 323 8192 :=
  ⟨(.split (.box (-35) 645 16384) (.box (-35) 647 16384) (.box (-33) 645 16384) (.box (-33) 647 16384)),by decide +kernel⟩

private theorem part5n443 : Verified (leaf row5 295000 480000 889000) (-9) 161 4096 :=
  branch (-9) 161 4096 part5n444 part5n445 part5n446 part5n447

private theorem part5n449 : Verified (leaf row5 295000 480000 889000) (-19) 325 8192 :=
  ⟨(.split (.box (-39) 649 16384) (.box (-39) 651 16384) (.split (.box (-75) 1297 32768) (.box (-75) 1299 32768) (.box (-73) 1297 32768) (.box (-73) 1299 32768)) (.split (.box (-75) 1301 32768) (.box (-75) 1303 32768) (.box (-73) 1301 32768) (.box (-73) 1303 32768))),by decide +kernel⟩

private theorem part5n451 : Verified (leaf row5 295000 480000 889000) (-39) 653 16384 :=
  ⟨(.box (-39) 653 16384),by decide +kernel⟩

private theorem part5n452 : Verified (leaf row5 295000 480000 889000) (-39) 655 16384 :=
  ⟨(.split (.box (-79) 1309 32768) (.box (-79) 1311 32768) (.box (-77) 1309 32768) (.box (-77) 1311 32768)),by decide +kernel⟩

private theorem part5n453 : Verified (leaf row5 295000 480000 889000) (-37) 653 16384 :=
  ⟨(.split (.box (-75) 1305 32768) (.box (-75) 1307 32768) (.box (-73) 1305 32768) (.box (-73) 1307 32768)),by decide +kernel⟩

private theorem part5n454 : Verified (leaf row5 295000 480000 889000) (-37) 655 16384 :=
  ⟨(.split (.split (.box (-151) 2617 65536) (.box (-151) 2619 65536) (.box (-149) 2617 65536) (.box (-149) 2619 65536)) (.split (.box (-151) 2621 65536) (.box (-151) 2623 65536) (.box (-149) 2621 65536) (.box (-149) 2623 65536)) (.box (-73) 1309 32768) (.split (.box (-147) 2621 65536) (.box (-147) 2623 65536) (.box (-145) 2621 65536) (.box (-145) 2623 65536))),by decide +kernel⟩

private theorem part5n450 : Verified (leaf row5 295000 480000 889000) (-19) 327 8192 :=
  branch (-19) 327 8192 part5n451 part5n452 part5n453 part5n454

private theorem part5n455 : Verified (leaf row5 295000 480000 889000) (-17) 325 8192 :=
  ⟨(.split (.split (.box (-71) 1297 32768) (.box (-71) 1299 32768) (.box (-69) 1297 32768) (.box (-69) 1299 32768)) (.split (.box (-71) 1301 32768) (.box (-71) 1303 32768) (.box (-69) 1301 32768) (.box (-69) 1303 32768)) (.box (-33) 649 16384) (.box (-33) 651 16384)),by decide +kernel⟩

private theorem part5n456 : Verified (leaf row5 295000 480000 889000) (-17) 327 8192 :=
  ⟨(.split (.split (.box (-71) 1305 32768) (.box (-71) 1307 32768) (.box (-69) 1305 32768) (.box (-69) 1307 32768)) (.split (.box (-71) 1309 32768) (.box (-71) 1311 32768) (.box (-69) 1309 32768) (.box (-69) 1311 32768)) (.box (-33) 653 16384) (.box (-33) 655 16384)),by decide +kernel⟩

private theorem part5n448 : Verified (leaf row5 295000 480000 889000) (-9) 163 4096 :=
  branch (-9) 163 4096 part5n449 part5n450 part5n455 part5n456

private theorem part5n440 : Verified (leaf row5 295000 480000 889000) (-5) 81 2048 :=
  branch (-5) 81 2048 part5n441 part5n442 part5n443 part5n448

private theorem part5n458 : Verified (leaf row5 295000 480000 889000) (-11) 165 4096 :=
  ⟨(.split (.box (-23) 329 8192) (.box (-23) 331 8192) (.box (-21) 329 8192) (.split (.box (-43) 661 16384) (.box (-43) 663 16384) (.box (-41) 661 16384) (.box (-41) 663 16384))),by decide +kernel⟩

private theorem part5n459 : Verified (leaf row5 295000 480000 889000) (-11) 167 4096 :=
  ⟨(.split (.box (-23) 333 8192) (.box (-23) 335 8192) (.split (.box (-43) 665 16384) (.box (-43) 667 16384) (.box (-41) 665 16384) (.box (-41) 667 16384)) (.split (.box (-43) 669 16384) (.box (-43) 671 16384) (.box (-41) 669 16384) (.box (-41) 671 16384))),by decide +kernel⟩

private theorem part5n462 : Verified (leaf row5 295000 480000 889000) (-39) 657 16384 :=
  ⟨(.split (.box (-79) 1313 32768) (.box (-79) 1315 32768) (.box (-77) 1313 32768) (.box (-77) 1315 32768)),by decide +kernel⟩

private theorem part5n463 : Verified (leaf row5 295000 480000 889000) (-39) 659 16384 :=
  ⟨(.split (.box (-79) 1317 32768) (.box (-79) 1319 32768) (.box (-77) 1317 32768) (.split (.box (-155) 2637 65536) (.box (-155) 2639 65536) (.box (-153) 2637 65536) (.box (-153) 2639 65536))),by decide +kernel⟩

private theorem part5n465 : Verified (leaf row5 295000 480000 889000) (-75) 1313 32768 :=
  ⟨(.split (.box (-151) 2625 65536) (.box (-151) 2627 65536) (.box (-149) 2625 65536) (.box (-149) 2627 65536)),by decide +kernel⟩

private theorem part5n466 : Verified (leaf row5 295000 480000 889000) (-75) 1315 32768 :=
  ⟨(.split (.box (-151) 2629 65536) (.box (-151) 2631 65536) (.split (.box (-299) 5257 131072) (.box (-299) 5259 131072) (.box (-297) 5257 131072) (.box (-297) 5259 131072)) (.split (.box (-299) 5261 131072) (.box (-299) 5263 131072) (.box (-297) 5261 131072) (.box (-297) 5263 131072))),by decide +kernel⟩

private theorem part5n467 : Verified (leaf row5 295000 480000 889000) (-73) 1313 32768 :=
  ⟨(.split (.box (-147) 2625 65536) (.box (-147) 2627 65536) (.box (-145) 2625 65536) (.box (-145) 2627 65536)),by decide +kernel⟩

private theorem part5n468 : Verified (leaf row5 295000 480000 889000) (-73) 1315 32768 :=
  ⟨(.split (.box (-147) 2629 65536) (.split (.box (-295) 5261 131072) (.box (-295) 5263 131072) (.box (-293) 5261 131072) (.box (-293) 5263 131072)) (.box (-145) 2629 65536) (.box (-145) 2631 65536)),by decide +kernel⟩

private theorem part5n464 : Verified (leaf row5 295000 480000 889000) (-37) 657 16384 :=
  branch (-37) 657 16384 part5n465 part5n466 part5n467 part5n468

private theorem part5n471 : Verified (leaf row5 295000 480000 889000) (-151) 2633 65536 :=
  ⟨(.box (-151) 2633 65536),by decide +kernel⟩

private theorem part5n472 : Verified (leaf row5 295000 480000 889000) (-151) 2635 65536 :=
  ⟨(.split (.box (-303) 5269 131072) (.box (-303) 5271 131072) (.box (-301) 5269 131072) (.box (-301) 5271 131072)),by decide +kernel⟩

private theorem part5n473 : Verified (leaf row5 295000 480000 889000) (-149) 2633 65536 :=
  ⟨(.split (.box (-299) 5265 131072) (.box (-299) 5267 131072) (.box (-297) 5265 131072) (.box (-297) 5267 131072)),by decide +kernel⟩

private theorem part5n474 : Verified (leaf row5 295000 480000 889000) (-149) 2635 65536 :=
  ⟨(.split (.box (-299) 5269 131072) (.split (.box (-599) 10541 262144) (.box (-599) 10543 262144) (.box (-597) 10541 262144) (.box (-597) 10543 262144)) (.box (-297) 5269 131072) (.box (-297) 5271 131072)),by decide +kernel⟩

private theorem part5n470 : Verified (leaf row5 295000 480000 889000) (-75) 1317 32768 :=
  branch (-75) 1317 32768 part5n471 part5n472 part5n473 part5n474

private theorem part5n476 : Verified (leaf row5 295000 480000 889000) (-151) 2637 65536 :=
  ⟨(.split (.box (-303) 5273 131072) (.box (-303) 5275 131072) (.box (-301) 5273 131072) (.box (-301) 5275 131072)),by decide +kernel⟩

private theorem part5n477 : Verified (leaf row5 295000 480000 889000) (-151) 2639 65536 :=
  ⟨(.split (.box (-303) 5277 131072) (.box (-303) 5279 131072) (.box (-301) 5277 131072) (.split (.box (-603) 10557 262144) (.box (-603) 10559 262144) (.box (-601) 10557 262144) (.box (-601) 10559 262144))),by decide +kernel⟩

private theorem part5n479 : Verified (leaf row5 295000 480000 889000) (-299) 5273 131072 :=
  ⟨(.split (.box (-599) 10545 262144) (.box (-599) 10547 262144) (.box (-597) 10545 262144) (.box (-597) 10547 262144)),by decide +kernel⟩

private theorem part5n480 : Verified (leaf row5 295000 480000 889000) (-299) 5275 131072 :=
  ⟨(.split (.box (-599) 10549 262144) (.box (-599) 10551 262144) (.box (-597) 10549 262144) (.box (-597) 10551 262144)),by decide +kernel⟩

private theorem part5n481 : Verified (leaf row5 295000 480000 889000) (-297) 5273 131072 :=
  ⟨(.split (.box (-595) 10545 262144) (.box (-595) 10547 262144) (.box (-593) 10545 262144) (.box (-593) 10547 262144)),by decide +kernel⟩

private theorem part5n482 : Verified (leaf row5 295000 480000 889000) (-297) 5275 131072 :=
  ⟨(.split (.box (-595) 10549 262144) (.box (-595) 10551 262144) (.box (-593) 10549 262144) (.box (-593) 10551 262144)),by decide +kernel⟩

private theorem part5n478 : Verified (leaf row5 295000 480000 889000) (-149) 2637 65536 :=
  branch (-149) 2637 65536 part5n479 part5n480 part5n481 part5n482

private theorem part5n484 : Verified (leaf row5 295000 480000 889000) (-299) 5277 131072 :=
  ⟨(.split (.box (-599) 10553 262144) (.box (-599) 10555 262144) (.box (-597) 10553 262144) (.box (-597) 10555 262144)),by decide +kernel⟩

private theorem part5n485 : Verified (leaf row5 295000 480000 889000) (-299) 5279 131072 :=
  ⟨(.split (.split (.box (-1199) 21113 524288) (.box (-1199) 21115 524288) (.box (-1197) 21113 524288) (.box (-1197) 21115 524288)) (.split (.box (-1199) 21117 524288) (.box (-1199) 21119 524288) (.box (-1197) 21117 524288) (.box (-1197) 21119 524288)) (.box (-597) 10557 262144) (.split (.box (-1195) 21117 524288) (.box (-1195) 21119 524288) (.box (-1193) 21117 524288) (.box (-1193) 21119 524288))),by decide +kernel⟩

private theorem part5n486 : Verified (leaf row5 295000 480000 889000) (-297) 5277 131072 :=
  ⟨(.split (.box (-595) 10553 262144) (.box (-595) 10555 262144) (.box (-593) 10553 262144) (.box (-593) 10555 262144)),by decide +kernel⟩

private theorem part5n487 : Verified (leaf row5 295000 480000 889000) (-297) 5279 131072 :=
  ⟨(.split (.box (-595) 10557 262144) (.box (-595) 10559 262144) (.box (-593) 10557 262144) (.box (-593) 10559 262144)),by decide +kernel⟩

private theorem part5n483 : Verified (leaf row5 295000 480000 889000) (-149) 2639 65536 :=
  branch (-149) 2639 65536 part5n484 part5n485 part5n486 part5n487

private theorem part5n475 : Verified (leaf row5 295000 480000 889000) (-75) 1319 32768 :=
  branch (-75) 1319 32768 part5n476 part5n477 part5n478 part5n483

private theorem part5n488 : Verified (leaf row5 295000 480000 889000) (-73) 1317 32768 :=
  ⟨(.split (.split (.box (-295) 5265 131072) (.box (-295) 5267 131072) (.box (-293) 5265 131072) (.box (-293) 5267 131072)) (.split (.box (-295) 5269 131072) (.box (-295) 5271 131072) (.box (-293) 5269 131072) (.box (-293) 5271 131072)) (.box (-145) 2633 65536) (.box (-145) 2635 65536)),by decide +kernel⟩

private theorem part5n489 : Verified (leaf row5 295000 480000 889000) (-73) 1319 32768 :=
  ⟨(.split (.split (.box (-295) 5273 131072) (.box (-295) 5275 131072) (.box (-293) 5273 131072) (.box (-293) 5275 131072)) (.split (.box (-295) 5277 131072) (.box (-295) 5279 131072) (.box (-293) 5277 131072) (.box (-293) 5279 131072)) (.box (-145) 2637 65536) (.box (-145) 2639 65536)),by decide +kernel⟩

private theorem part5n469 : Verified (leaf row5 295000 480000 889000) (-37) 659 16384 :=
  branch (-37) 659 16384 part5n470 part5n475 part5n488 part5n489

private theorem part5n461 : Verified (leaf row5 295000 480000 889000) (-19) 329 8192 :=
  branch (-19) 329 8192 part5n462 part5n463 part5n464 part5n469

private theorem part5n491 : Verified (leaf row5 295000 480000 889000) (-39) 661 16384 :=
  ⟨(.split (.box (-79) 1321 32768) (.box (-79) 1323 32768) (.split (.box (-155) 2641 65536) (.box (-155) 2643 65536) (.box (-153) 2641 65536) (.box (-153) 2643 65536)) (.split (.box (-155) 2645 65536) (.box (-155) 2647 65536) (.box (-153) 2645 65536) (.box (-153) 2647 65536))),by decide +kernel⟩

private theorem part5n492 : Verified (leaf row5 295000 480000 889000) (-39) 663 16384 :=
  ⟨(.split (.box (-79) 1325 32768) (.box (-79) 1327 32768) (.split (.box (-155) 2649 65536) (.box (-155) 2651 65536) (.box (-153) 2649 65536) (.box (-153) 2651 65536)) (.split (.box (-155) 2653 65536) (.box (-155) 2655 65536) (.box (-153) 2653 65536) (.box (-153) 2655 65536))),by decide +kernel⟩

private theorem part5n495 : Verified (leaf row5 295000 480000 889000) (-151) 2641 65536 :=
  ⟨(.split (.box (-303) 5281 131072) (.box (-303) 5283 131072) (.split (.box (-603) 10561 262144) (.box (-603) 10563 262144) (.box (-601) 10561 262144) (.box (-601) 10563 262144)) (.split (.box (-603) 10565 262144) (.box (-603) 10567 262144) (.box (-601) 10565 262144) (.box (-601) 10567 262144))),by decide +kernel⟩

private theorem part5n497 : Verified (leaf row5 295000 480000 889000) (-303) 5285 131072 :=
  ⟨(.box (-303) 5285 131072),by decide +kernel⟩

private theorem part5n498 : Verified (leaf row5 295000 480000 889000) (-303) 5287 131072 :=
  ⟨(.box (-303) 5287 131072),by decide +kernel⟩

private theorem part5n499 : Verified (leaf row5 295000 480000 889000) (-301) 5285 131072 :=
  ⟨(.split (.box (-603) 10569 262144) (.box (-603) 10571 262144) (.box (-601) 10569 262144) (.split (.box (-1203) 21141 524288) (.box (-1203) 21143 524288) (.box (-1201) 21141 524288) (.box (-1201) 21143 524288))),by decide +kernel⟩

private theorem part5n500 : Verified (leaf row5 295000 480000 889000) (-301) 5287 131072 :=
  ⟨(.split (.box (-603) 10573 262144) (.box (-603) 10575 262144) (.split (.box (-1203) 21145 524288) (.box (-1203) 21147 524288) (.box (-1201) 21145 524288) (.box (-1201) 21147 524288)) (.split (.box (-1203) 21149 524288) (.box (-1203) 21151 524288) (.box (-1201) 21149 524288) (.box (-1201) 21151 524288))),by decide +kernel⟩

private theorem part5n496 : Verified (leaf row5 295000 480000 889000) (-151) 2643 65536 :=
  branch (-151) 2643 65536 part5n497 part5n498 part5n499 part5n500

private theorem part5n503 : Verified (leaf row5 295000 480000 889000) (-599) 10561 262144 :=
  ⟨(.split (.box (-1199) 21121 524288) (.box (-1199) 21123 524288) (.box (-1197) 21121 524288) (.box (-1197) 21123 524288)),by decide +kernel⟩

private theorem part5n504 : Verified (leaf row5 295000 480000 889000) (-599) 10563 262144 :=
  ⟨(.split (.box (-1199) 21125 524288) (.box (-1199) 21127 524288) (.box (-1197) 21125 524288) (.box (-1197) 21127 524288)),by decide +kernel⟩

private theorem part5n505 : Verified (leaf row5 295000 480000 889000) (-597) 10561 262144 :=
  ⟨(.split (.box (-1195) 21121 524288) (.box (-1195) 21123 524288) (.box (-1193) 21121 524288) (.box (-1193) 21123 524288)),by decide +kernel⟩

private theorem part5n506 : Verified (leaf row5 295000 480000 889000) (-597) 10563 262144 :=
  ⟨(.split (.box (-1195) 21125 524288) (.box (-1195) 21127 524288) (.box (-1193) 21125 524288) (.box (-1193) 21127 524288)),by decide +kernel⟩

private theorem part5n502 : Verified (leaf row5 295000 480000 889000) (-299) 5281 131072 :=
  branch (-299) 5281 131072 part5n503 part5n504 part5n505 part5n506

private theorem part5n508 : Verified (leaf row5 295000 480000 889000) (-599) 10565 262144 :=
  ⟨(.split (.box (-1199) 21129 524288) (.box (-1199) 21131 524288) (.box (-1197) 21129 524288) (.box (-1197) 21131 524288)),by decide +kernel⟩

private theorem part5n509 : Verified (leaf row5 295000 480000 889000) (-599) 10567 262144 :=
  ⟨(.split (.box (-1199) 21133 524288) (.box (-1199) 21135 524288) (.box (-1197) 21133 524288) (.box (-1197) 21135 524288)),by decide +kernel⟩

private theorem part5n510 : Verified (leaf row5 295000 480000 889000) (-597) 10565 262144 :=
  ⟨(.split (.box (-1195) 21129 524288) (.box (-1195) 21131 524288) (.box (-1193) 21129 524288) (.box (-1193) 21131 524288)),by decide +kernel⟩

private theorem part5n511 : Verified (leaf row5 295000 480000 889000) (-597) 10567 262144 :=
  ⟨(.split (.box (-1195) 21133 524288) (.box (-1195) 21135 524288) (.box (-1193) 21133 524288) (.box (-1193) 21135 524288)),by decide +kernel⟩

private theorem part5n507 : Verified (leaf row5 295000 480000 889000) (-299) 5283 131072 :=
  branch (-299) 5283 131072 part5n508 part5n509 part5n510 part5n511

private theorem part5n512 : Verified (leaf row5 295000 480000 889000) (-297) 5281 131072 :=
  ⟨(.split (.box (-595) 10561 262144) (.box (-595) 10563 262144) (.box (-593) 10561 262144) (.box (-593) 10563 262144)),by decide +kernel⟩

private theorem part5n513 : Verified (leaf row5 295000 480000 889000) (-297) 5283 131072 :=
  ⟨(.split (.box (-595) 10565 262144) (.box (-595) 10567 262144) (.box (-593) 10565 262144) (.box (-593) 10567 262144)),by decide +kernel⟩

private theorem part5n501 : Verified (leaf row5 295000 480000 889000) (-149) 2641 65536 :=
  branch (-149) 2641 65536 part5n502 part5n507 part5n512 part5n513

private theorem part5n516 : Verified (leaf row5 295000 480000 889000) (-599) 10569 262144 :=
  ⟨(.split (.box (-1199) 21137 524288) (.box (-1199) 21139 524288) (.box (-1197) 21137 524288) (.box (-1197) 21139 524288)),by decide +kernel⟩

private theorem part5n517 : Verified (leaf row5 295000 480000 889000) (-599) 10571 262144 :=
  ⟨(.split (.box (-1199) 21141 524288) (.box (-1199) 21143 524288) (.box (-1197) 21141 524288) (.box (-1197) 21143 524288)),by decide +kernel⟩

private theorem part5n518 : Verified (leaf row5 295000 480000 889000) (-597) 10569 262144 :=
  ⟨(.split (.box (-1195) 21137 524288) (.box (-1195) 21139 524288) (.box (-1193) 21137 524288) (.box (-1193) 21139 524288)),by decide +kernel⟩

private theorem part5n519 : Verified (leaf row5 295000 480000 889000) (-597) 10571 262144 :=
  ⟨(.split (.box (-1195) 21141 524288) (.box (-1195) 21143 524288) (.box (-1193) 21141 524288) (.box (-1193) 21143 524288)),by decide +kernel⟩

private theorem part5n515 : Verified (leaf row5 295000 480000 889000) (-299) 5285 131072 :=
  branch (-299) 5285 131072 part5n516 part5n517 part5n518 part5n519

private theorem part5n520 : Verified (leaf row5 295000 480000 889000) (-299) 5287 131072 :=
  ⟨(.split (.split (.box (-1199) 21145 524288) (.box (-1199) 21147 524288) (.box (-1197) 21145 524288) (.box (-1197) 21147 524288)) (.split (.box (-1199) 21149 524288) (.box (-1199) 21151 524288) (.box (-1197) 21149 524288) (.box (-1197) 21151 524288)) (.box (-597) 10573 262144) (.box (-597) 10575 262144)),by decide +kernel⟩

private theorem part5n521 : Verified (leaf row5 295000 480000 889000) (-297) 5285 131072 :=
  ⟨(.box (-297) 5285 131072),by decide +kernel⟩

private theorem part5n522 : Verified (leaf row5 295000 480000 889000) (-297) 5287 131072 :=
  ⟨(.box (-297) 5287 131072),by decide +kernel⟩

private theorem part5n514 : Verified (leaf row5 295000 480000 889000) (-149) 2643 65536 :=
  branch (-149) 2643 65536 part5n515 part5n520 part5n521 part5n522

private theorem part5n494 : Verified (leaf row5 295000 480000 889000) (-75) 1321 32768 :=
  branch (-75) 1321 32768 part5n495 part5n496 part5n501 part5n514

private theorem part5n524 : Verified (leaf row5 295000 480000 889000) (-151) 2645 65536 :=
  ⟨(.split (.box (-303) 5289 131072) (.box (-303) 5291 131072) (.split (.box (-603) 10577 262144) (.box (-603) 10579 262144) (.box (-601) 10577 262144) (.box (-601) 10579 262144)) (.split (.box (-603) 10581 262144) (.box (-603) 10583 262144) (.box (-601) 10581 262144) (.box (-601) 10583 262144))),by decide +kernel⟩

private theorem part5n525 : Verified (leaf row5 295000 480000 889000) (-151) 2647 65536 :=
  ⟨(.split (.box (-303) 5293 131072) (.box (-303) 5295 131072) (.split (.box (-603) 10585 262144) (.box (-603) 10587 262144) (.box (-601) 10585 262144) (.box (-601) 10587 262144)) (.box (-301) 5295 131072)),by decide +kernel⟩

private theorem part5n526 : Verified (leaf row5 295000 480000 889000) (-149) 2645 65536 :=
  ⟨(.split (.split (.split (.box (-1199) 21153 524288) (.box (-1199) 21155 524288) (.box (-1197) 21153 524288) (.box (-1197) 21155 524288)) (.box (-599) 10579 262144) (.box (-597) 10577 262144) (.box (-597) 10579 262144)) (.split (.box (-599) 10581 262144) (.box (-599) 10583 262144) (.box (-597) 10581 262144) (.box (-597) 10583 262144)) (.box (-297) 5289 131072) (.box (-297) 5291 131072)),by decide +kernel⟩

private theorem part5n527 : Verified (leaf row5 295000 480000 889000) (-149) 2647 65536 :=
  ⟨(.split (.split (.box (-599) 10585 262144) (.box (-599) 10587 262144) (.box (-597) 10585 262144) (.box (-597) 10587 262144)) (.split (.box (-599) 10589 262144) (.box (-599) 10591 262144) (.box (-597) 10589 262144) (.box (-597) 10591 262144)) (.box (-297) 5293 131072) (.box (-297) 5295 131072)),by decide +kernel⟩

private theorem part5n523 : Verified (leaf row5 295000 480000 889000) (-75) 1323 32768 :=
  branch (-75) 1323 32768 part5n524 part5n525 part5n526 part5n527

private theorem part5n528 : Verified (leaf row5 295000 480000 889000) (-73) 1321 32768 :=
  ⟨(.split (.box (-147) 2641 65536) (.box (-147) 2643 65536) (.box (-145) 2641 65536) (.box (-145) 2643 65536)),by decide +kernel⟩

private theorem part5n529 : Verified (leaf row5 295000 480000 889000) (-73) 1323 32768 :=
  ⟨(.split (.box (-147) 2645 65536) (.box (-147) 2647 65536) (.box (-145) 2645 65536) (.box (-145) 2647 65536)),by decide +kernel⟩

private theorem part5n493 : Verified (leaf row5 295000 480000 889000) (-37) 661 16384 :=
  branch (-37) 661 16384 part5n494 part5n523 part5n528 part5n529

private theorem part5n532 : Verified (leaf row5 295000 480000 889000) (-151) 2649 65536 :=
  ⟨(.split (.box (-303) 5297 131072) (.box (-303) 5299 131072) (.box (-301) 5297 131072) (.box (-301) 5299 131072)),by decide +kernel⟩

private theorem part5n533 : Verified (leaf row5 295000 480000 889000) (-151) 2651 65536 :=
  ⟨(.split (.box (-303) 5301 131072) (.box (-303) 5303 131072) (.box (-301) 5301 131072) (.box (-301) 5303 131072)),by decide +kernel⟩

private theorem part5n534 : Verified (leaf row5 295000 480000 889000) (-149) 2649 65536 :=
  ⟨(.split (.box (-299) 5297 131072) (.box (-299) 5299 131072) (.box (-297) 5297 131072) (.box (-297) 5299 131072)),by decide +kernel⟩

private theorem part5n535 : Verified (leaf row5 295000 480000 889000) (-149) 2651 65536 :=
  ⟨(.split (.box (-299) 5301 131072) (.box (-299) 5303 131072) (.box (-297) 5301 131072) (.box (-297) 5303 131072)),by decide +kernel⟩

private theorem part5n531 : Verified (leaf row5 295000 480000 889000) (-75) 1325 32768 :=
  branch (-75) 1325 32768 part5n532 part5n533 part5n534 part5n535

private theorem part5n536 : Verified (leaf row5 295000 480000 889000) (-75) 1327 32768 :=
  ⟨(.split (.box (-151) 2653 65536) (.box (-151) 2655 65536) (.box (-149) 2653 65536) (.box (-149) 2655 65536)),by decide +kernel⟩

private theorem part5n537 : Verified (leaf row5 295000 480000 889000) (-73) 1325 32768 :=
  ⟨(.split (.box (-147) 2649 65536) (.box (-147) 2651 65536) (.box (-145) 2649 65536) (.box (-145) 2651 65536)),by decide +kernel⟩

private theorem part5n538 : Verified (leaf row5 295000 480000 889000) (-73) 1327 32768 :=
  ⟨(.box (-73) 1327 32768),by decide +kernel⟩

private theorem part5n530 : Verified (leaf row5 295000 480000 889000) (-37) 663 16384 :=
  branch (-37) 663 16384 part5n531 part5n536 part5n537 part5n538

private theorem part5n490 : Verified (leaf row5 295000 480000 889000) (-19) 331 8192 :=
  branch (-19) 331 8192 part5n491 part5n492 part5n493 part5n530

private theorem part5n539 : Verified (leaf row5 295000 480000 889000) (-17) 329 8192 :=
  ⟨(.split (.split (.box (-71) 1313 32768) (.box (-71) 1315 32768) (.box (-69) 1313 32768) (.box (-69) 1315 32768)) (.split (.box (-71) 1317 32768) (.box (-71) 1319 32768) (.box (-69) 1317 32768) (.box (-69) 1319 32768)) (.box (-33) 657 16384) (.box (-33) 659 16384)),by decide +kernel⟩

private theorem part5n540 : Verified (leaf row5 295000 480000 889000) (-17) 331 8192 :=
  ⟨(.split (.split (.box (-71) 1321 32768) (.box (-71) 1323 32768) (.box (-69) 1321 32768) (.box (-69) 1323 32768)) (.box (-35) 663 16384) (.box (-33) 661 16384) (.box (-33) 663 16384)),by decide +kernel⟩

private theorem part5n460 : Verified (leaf row5 295000 480000 889000) (-9) 165 4096 :=
  branch (-9) 165 4096 part5n461 part5n490 part5n539 part5n540

private theorem part5n543 : Verified (leaf row5 295000 480000 889000) (-39) 665 16384 :=
  ⟨(.split (.box (-79) 1329 32768) (.box (-79) 1331 32768) (.split (.box (-155) 2657 65536) (.box (-155) 2659 65536) (.box (-153) 2657 65536) (.box (-153) 2659 65536)) (.split (.box (-155) 2661 65536) (.box (-155) 2663 65536) (.box (-153) 2661 65536) (.box (-153) 2663 65536))),by decide +kernel⟩

private theorem part5n544 : Verified (leaf row5 295000 480000 889000) (-39) 667 16384 :=
  ⟨(.split (.box (-79) 1333 32768) (.box (-79) 1335 32768) (.box (-77) 1333 32768) (.box (-77) 1335 32768)),by decide +kernel⟩

private theorem part5n545 : Verified (leaf row5 295000 480000 889000) (-37) 665 16384 :=
  ⟨(.split (.split (.box (-151) 2657 65536) (.box (-151) 2659 65536) (.box (-149) 2657 65536) (.box (-149) 2659 65536)) (.split (.box (-151) 2661 65536) (.box (-151) 2663 65536) (.box (-149) 2661 65536) (.box (-149) 2663 65536)) (.box (-73) 1329 32768) (.box (-73) 1331 32768)),by decide +kernel⟩

private theorem part5n546 : Verified (leaf row5 295000 480000 889000) (-37) 667 16384 :=
  ⟨(.split (.split (.box (-151) 2665 65536) (.box (-151) 2667 65536) (.box (-149) 2665 65536) (.box (-149) 2667 65536)) (.box (-75) 1335 32768) (.box (-73) 1333 32768) (.box (-73) 1335 32768)),by decide +kernel⟩

private theorem part5n542 : Verified (leaf row5 295000 480000 889000) (-19) 333 8192 :=
  branch (-19) 333 8192 part5n543 part5n544 part5n545 part5n546

private theorem part5n548 : Verified (leaf row5 295000 480000 889000) (-39) 669 16384 :=
  ⟨(.split (.box (-79) 1337 32768) (.box (-79) 1339 32768) (.box (-77) 1337 32768) (.box (-77) 1339 32768)),by decide +kernel⟩

private theorem part5n549 : Verified (leaf row5 295000 480000 889000) (-39) 671 16384 :=
  ⟨(.split (.box (-79) 1341 32768) (.box (-79) 1343 32768) (.box (-77) 1341 32768) (.box (-77) 1343 32768)),by decide +kernel⟩

private theorem part5n550 : Verified (leaf row5 295000 480000 889000) (-37) 669 16384 :=
  ⟨(.split (.box (-75) 1337 32768) (.box (-75) 1339 32768) (.box (-73) 1337 32768) (.box (-73) 1339 32768)),by decide +kernel⟩

private theorem part5n551 : Verified (leaf row5 295000 480000 889000) (-37) 671 16384 :=
  ⟨(.split (.box (-75) 1341 32768) (.box (-75) 1343 32768) (.box (-73) 1341 32768) (.box (-73) 1343 32768)),by decide +kernel⟩

private theorem part5n547 : Verified (leaf row5 295000 480000 889000) (-19) 335 8192 :=
  branch (-19) 335 8192 part5n548 part5n549 part5n550 part5n551

private theorem part5n552 : Verified (leaf row5 295000 480000 889000) (-17) 333 8192 :=
  ⟨(.split (.box (-35) 665 16384) (.box (-35) 667 16384) (.box (-33) 665 16384) (.box (-33) 667 16384)),by decide +kernel⟩

private theorem part5n553 : Verified (leaf row5 295000 480000 889000) (-17) 335 8192 :=
  ⟨(.split (.box (-35) 669 16384) (.box (-35) 671 16384) (.box (-33) 669 16384) (.box (-33) 671 16384)),by decide +kernel⟩

private theorem part5n541 : Verified (leaf row5 295000 480000 889000) (-9) 167 4096 :=
  branch (-9) 167 4096 part5n542 part5n547 part5n552 part5n553

private theorem part5n457 : Verified (leaf row5 295000 480000 889000) (-5) 83 2048 :=
  branch (-5) 83 2048 part5n458 part5n459 part5n460 part5n541

private theorem part5n437 : Verified (leaf row5 295000 480000 889000) (-3) 41 1024 :=
  branch (-3) 41 1024 part5n438 part5n439 part5n440 part5n457

private theorem part5n555 : Verified (leaf row5 295000 480000 889000) (-7) 85 2048 :=
  ⟨(.split (.box (-15) 169 4096) (.box (-15) 171 4096) (.box (-13) 169 4096) (.box (-13) 171 4096)),by decide +kernel⟩

private theorem part5n556 : Verified (leaf row5 295000 480000 889000) (-7) 87 2048 :=
  ⟨(.split (.box (-15) 173 4096) (.box (-15) 175 4096) (.box (-13) 173 4096) (.box (-13) 175 4096)),by decide +kernel⟩

private theorem part5n558 : Verified (leaf row5 295000 480000 889000) (-11) 169 4096 :=
  ⟨(.split (.box (-23) 337 8192) (.box (-23) 339 8192) (.split (.box (-43) 673 16384) (.box (-43) 675 16384) (.box (-41) 673 16384) (.box (-41) 675 16384)) (.split (.box (-43) 677 16384) (.box (-43) 679 16384) (.box (-41) 677 16384) (.box (-41) 679 16384))),by decide +kernel⟩

private theorem part5n559 : Verified (leaf row5 295000 480000 889000) (-11) 171 4096 :=
  ⟨(.split (.box (-23) 341 8192) (.box (-23) 343 8192) (.split (.box (-43) 681 16384) (.box (-43) 683 16384) (.box (-41) 681 16384) (.box (-41) 683 16384)) (.box (-21) 343 8192)),by decide +kernel⟩

private theorem part5n560 : Verified (leaf row5 295000 480000 889000) (-9) 169 4096 :=
  ⟨(.split (.split (.box (-39) 673 16384) (.box (-39) 675 16384) (.box (-37) 673 16384) (.box (-37) 675 16384)) (.split (.box (-39) 677 16384) (.box (-39) 679 16384) (.box (-37) 677 16384) (.box (-37) 679 16384)) (.box (-17) 337 8192) (.box (-17) 339 8192)),by decide +kernel⟩

private theorem part5n561 : Verified (leaf row5 295000 480000 889000) (-9) 171 4096 :=
  ⟨(.split (.split (.box (-39) 681 16384) (.box (-39) 683 16384) (.box (-37) 681 16384) (.box (-37) 683 16384)) (.split (.box (-39) 685 16384) (.box (-39) 687 16384) (.box (-37) 685 16384) (.box (-37) 687 16384)) (.box (-17) 341 8192) (.box (-17) 343 8192)),by decide +kernel⟩

private theorem part5n557 : Verified (leaf row5 295000 480000 889000) (-5) 85 2048 :=
  branch (-5) 85 2048 part5n558 part5n559 part5n560 part5n561

private theorem part5n563 : Verified (leaf row5 295000 480000 889000) (-11) 173 4096 :=
  ⟨(.split (.box (-23) 345 8192) (.box (-23) 347 8192) (.box (-21) 345 8192) (.box (-21) 347 8192)),by decide +kernel⟩

private theorem part5n564 : Verified (leaf row5 295000 480000 889000) (-11) 175 4096 :=
  ⟨(.split (.box (-23) 349 8192) (.box (-23) 351 8192) (.box (-21) 349 8192) (.box (-21) 351 8192)),by decide +kernel⟩

private theorem part5n565 : Verified (leaf row5 295000 480000 889000) (-9) 173 4096 :=
  ⟨(.split (.box (-19) 345 8192) (.box (-19) 347 8192) (.box (-17) 345 8192) (.box (-17) 347 8192)),by decide +kernel⟩

private theorem part5n566 : Verified (leaf row5 295000 480000 889000) (-9) 175 4096 :=
  ⟨(.split (.box (-19) 349 8192) (.box (-19) 351 8192) (.box (-17) 349 8192) (.box (-17) 351 8192)),by decide +kernel⟩

private theorem part5n562 : Verified (leaf row5 295000 480000 889000) (-5) 87 2048 :=
  branch (-5) 87 2048 part5n563 part5n564 part5n565 part5n566

private theorem part5n554 : Verified (leaf row5 295000 480000 889000) (-3) 43 1024 :=
  branch (-3) 43 1024 part5n555 part5n556 part5n557 part5n562

private theorem part5n568 : Verified (leaf row5 295000 480000 889000) (-3) 81 2048 :=
  ⟨(.split (.split (.box (-15) 321 8192) (.box (-15) 323 8192) (.box (-13) 321 8192) (.box (-13) 323 8192)) (.split (.box (-15) 325 8192) (.box (-15) 327 8192) (.box (-13) 325 8192) (.box (-13) 327 8192)) (.box (-5) 161 4096) (.box (-5) 163 4096)),by decide +kernel⟩

private theorem part5n569 : Verified (leaf row5 295000 480000 889000) (-3) 83 2048 :=
  ⟨(.split (.split (.box (-15) 329 8192) (.box (-15) 331 8192) (.box (-13) 329 8192) (.box (-13) 331 8192)) (.split (.box (-15) 333 8192) (.box (-15) 335 8192) (.box (-13) 333 8192) (.box (-13) 335 8192)) (.box (-5) 165 4096) (.box (-5) 167 4096)),by decide +kernel⟩

private theorem part5n570 : Verified (leaf row5 295000 480000 889000) (-1) 81 2048 :=
  ⟨(.box (-1) 81 2048),by decide +kernel⟩

private theorem part5n571 : Verified (leaf row5 295000 480000 889000) (-1) 83 2048 :=
  ⟨(.box (-1) 83 2048),by decide +kernel⟩

private theorem part5n567 : Verified (leaf row5 295000 480000 889000) (-1) 41 1024 :=
  branch (-1) 41 1024 part5n568 part5n569 part5n570 part5n571

private theorem part5n572 : Verified (leaf row5 295000 480000 889000) (-1) 43 1024 :=
  ⟨(.split (.split (.box (-7) 169 4096) (.box (-7) 171 4096) (.box (-5) 169 4096) (.box (-5) 171 4096)) (.split (.box (-7) 173 4096) (.box (-7) 175 4096) (.box (-5) 173 4096) (.box (-5) 175 4096)) (.box (-1) 85 2048) (.box (-1) 87 2048)),by decide +kernel⟩

private theorem part5n436 : Verified (leaf row5 295000 480000 889000) (-1) 21 512 :=
  branch (-1) 21 512 part5n437 part5n554 part5n567 part5n572

private theorem part5n575 : Verified (leaf row5 295000 480000 889000) (-7) 89 2048 :=
  ⟨(.split (.box (-15) 177 4096) (.box (-15) 179 4096) (.box (-13) 177 4096) (.box (-13) 179 4096)),by decide +kernel⟩

private theorem part5n576 : Verified (leaf row5 295000 480000 889000) (-7) 91 2048 :=
  ⟨(.split (.box (-15) 181 4096) (.box (-15) 183 4096) (.box (-13) 181 4096) (.box (-13) 183 4096)),by decide +kernel⟩

private theorem part5n577 : Verified (leaf row5 295000 480000 889000) (-5) 89 2048 :=
  ⟨(.split (.box (-11) 177 4096) (.box (-11) 179 4096) (.split (.box (-19) 353 8192) (.box (-19) 355 8192) (.box (-17) 353 8192) (.box (-17) 355 8192)) (.box (-9) 179 4096)),by decide +kernel⟩

private theorem part5n578 : Verified (leaf row5 295000 480000 889000) (-5) 91 2048 :=
  ⟨(.split (.box (-11) 181 4096) (.box (-11) 183 4096) (.box (-9) 181 4096) (.box (-9) 183 4096)),by decide +kernel⟩

private theorem part5n574 : Verified (leaf row5 295000 480000 889000) (-3) 45 1024 :=
  branch (-3) 45 1024 part5n575 part5n576 part5n577 part5n578

private theorem part5n579 : Verified (leaf row5 295000 480000 889000) (-3) 47 1024 :=
  ⟨(.split (.split (.box (-15) 185 4096) (.box (-15) 187 4096) (.box (-13) 185 4096) (.box (-13) 187 4096)) (.box (-7) 95 2048) (.split (.box (-11) 185 4096) (.box (-11) 187 4096) (.box (-9) 185 4096) (.box (-9) 187 4096)) (.split (.box (-11) 189 4096) (.box (-11) 191 4096) (.box (-9) 189 4096) (.box (-9) 191 4096))),by decide +kernel⟩

private theorem part5n580 : Verified (leaf row5 295000 480000 889000) (-1) 45 1024 :=
  ⟨(.split (.split (.box (-7) 177 4096) (.box (-7) 179 4096) (.box (-5) 177 4096) (.box (-5) 179 4096)) (.box (-3) 91 2048) (.box (-1) 89 2048) (.box (-1) 91 2048)),by decide +kernel⟩

private theorem part5n581 : Verified (leaf row5 295000 480000 889000) (-1) 47 1024 :=
  ⟨(.split (.box (-3) 93 2048) (.box (-3) 95 2048) (.box (-1) 93 2048) (.box (-1) 95 2048)),by decide +kernel⟩

private theorem part5n573 : Verified (leaf row5 295000 480000 889000) (-1) 23 512 :=
  branch (-1) 23 512 part5n574 part5n579 part5n580 part5n581

private theorem part5n433 : Verified (leaf row5 295000 480000 889000) (-1) 11 256 :=
  branch (-1) 11 256 part5n434 part5n435 part5n436 part5n573

private theorem part5n409 : Verified (leaf row5 295000 480000 889000) (-1) 5 128 :=
  branch (-1) 5 128 part5n410 part5n411 part5n412 part5n433

private theorem part5n583 : Verified (leaf row5 295000 480000 889000) (-3) 13 256 :=
  ⟨(.split (.box (-7) 25 512) (.box (-7) 27 512) (.box (-5) 25 512) (.box (-5) 27 512)),by decide +kernel⟩

private theorem part5n584 : Verified (leaf row5 295000 480000 889000) (-3) 15 256 :=
  ⟨(.split (.box (-7) 29 512) (.box (-7) 31 512) (.box (-5) 29 512) (.box (-5) 31 512)),by decide +kernel⟩

private theorem part5n586 : Verified (leaf row5 295000 480000 889000) (-3) 25 512 :=
  ⟨(.split (.box (-7) 49 1024) (.box (-7) 51 1024) (.box (-5) 49 1024) (.box (-5) 51 1024)),by decide +kernel⟩

private theorem part5n587 : Verified (leaf row5 295000 480000 889000) (-3) 27 512 :=
  ⟨(.split (.box (-7) 53 1024) (.box (-7) 55 1024) (.box (-5) 53 1024) (.box (-5) 55 1024)),by decide +kernel⟩

private theorem part5n589 : Verified (leaf row5 295000 480000 889000) (-3) 49 1024 :=
  ⟨(.split (.box (-7) 97 2048) (.box (-7) 99 2048) (.split (.box (-11) 193 4096) (.box (-11) 195 4096) (.box (-9) 193 4096) (.box (-9) 195 4096)) (.box (-5) 99 2048)),by decide +kernel⟩

private theorem part5n590 : Verified (leaf row5 295000 480000 889000) (-3) 51 1024 :=
  ⟨(.split (.box (-7) 101 2048) (.box (-7) 103 2048) (.box (-5) 101 2048) (.box (-5) 103 2048)),by decide +kernel⟩

private theorem part5n591 : Verified (leaf row5 295000 480000 889000) (-1) 49 1024 :=
  ⟨(.split (.box (-3) 97 2048) (.box (-3) 99 2048) (.box (-1) 97 2048) (.box (-1) 99 2048)),by decide +kernel⟩

private theorem part5n592 : Verified (leaf row5 295000 480000 889000) (-1) 51 1024 :=
  ⟨(.split (.box (-3) 101 2048) (.box (-3) 103 2048) (.box (-1) 101 2048) (.box (-1) 103 2048)),by decide +kernel⟩

private theorem part5n588 : Verified (leaf row5 295000 480000 889000) (-1) 25 512 :=
  branch (-1) 25 512 part5n589 part5n590 part5n591 part5n592

private theorem part5n593 : Verified (leaf row5 295000 480000 889000) (-1) 27 512 :=
  ⟨(.split (.split (.box (-7) 105 2048) (.box (-7) 107 2048) (.box (-5) 105 2048) (.box (-5) 107 2048)) (.split (.box (-7) 109 2048) (.box (-7) 111 2048) (.box (-5) 109 2048) (.box (-5) 111 2048)) (.split (.box (-3) 105 2048) (.box (-3) 107 2048) (.box (-1) 105 2048) (.box (-1) 107 2048)) (.box (-1) 55 1024)),by decide +kernel⟩

private theorem part5n585 : Verified (leaf row5 295000 480000 889000) (-1) 13 256 :=
  branch (-1) 13 256 part5n586 part5n587 part5n588 part5n593

private theorem part5n595 : Verified (leaf row5 295000 480000 889000) (-3) 29 512 :=
  ⟨(.split (.box (-7) 57 1024) (.box (-7) 59 1024) (.box (-5) 57 1024) (.box (-5) 59 1024)),by decide +kernel⟩

private theorem part5n596 : Verified (leaf row5 295000 480000 889000) (-3) 31 512 :=
  ⟨(.split (.box (-7) 61 1024) (.box (-7) 63 1024) (.box (-5) 61 1024) (.box (-5) 63 1024)),by decide +kernel⟩

private theorem part5n597 : Verified (leaf row5 295000 480000 889000) (-1) 29 512 :=
  ⟨(.split (.split (.box (-7) 113 2048) (.box (-7) 115 2048) (.box (-5) 113 2048) (.box (-5) 115 2048)) (.split (.box (-7) 117 2048) (.box (-7) 119 2048) (.box (-5) 117 2048) (.box (-5) 119 2048)) (.box (-1) 57 1024) (.box (-1) 59 1024)),by decide +kernel⟩

private theorem part5n598 : Verified (leaf row5 295000 480000 889000) (-1) 31 512 :=
  ⟨(.split (.box (-3) 61 1024) (.box (-3) 63 1024) (.box (-1) 61 1024) (.box (-1) 63 1024)),by decide +kernel⟩

private theorem part5n594 : Verified (leaf row5 295000 480000 889000) (-1) 15 256 :=
  branch (-1) 15 256 part5n595 part5n596 part5n597 part5n598

private theorem part5n582 : Verified (leaf row5 295000 480000 889000) (-1) 7 128 :=
  branch (-1) 7 128 part5n583 part5n584 part5n585 part5n594

private theorem part5n406 : Verified (leaf row5 295000 480000 889000) (-1) 3 64 :=
  branch (-1) 3 64 part5n407 part5n408 part5n409 part5n582

private theorem part5n186 : Verified (leaf row5 295000 480000 889000) (-1) 1 32 :=
  branch (-1) 1 32 part5n187 part5n208 part5n213 part5n406

private theorem part5n600 : Verified (leaf row5 295000 480000 889000) (-3) 5 64 :=
  ⟨(.split (.box (-7) 9 128) (.box (-7) 11 128) (.box (-5) 9 128) (.box (-5) 11 128)),by decide +kernel⟩

private theorem part5n601 : Verified (leaf row5 295000 480000 889000) (-3) 7 64 :=
  ⟨(.split (.box (-7) 13 128) (.box (-7) 15 128) (.box (-5) 13 128) (.box (-5) 15 128)),by decide +kernel⟩

private theorem part5n603 : Verified (leaf row5 295000 480000 889000) (-3) 9 128 :=
  ⟨(.split (.box (-7) 17 256) (.box (-7) 19 256) (.box (-5) 17 256) (.box (-5) 19 256)),by decide +kernel⟩

private theorem part5n604 : Verified (leaf row5 295000 480000 889000) (-3) 11 128 :=
  ⟨(.split (.box (-7) 21 256) (.box (-7) 23 256) (.box (-5) 21 256) (.box (-5) 23 256)),by decide +kernel⟩

private theorem part5n606 : Verified (leaf row5 295000 480000 889000) (-3) 17 256 :=
  ⟨(.split (.box (-7) 33 512) (.box (-7) 35 512) (.box (-5) 33 512) (.box (-5) 35 512)),by decide +kernel⟩

private theorem part5n607 : Verified (leaf row5 295000 480000 889000) (-3) 19 256 :=
  ⟨(.split (.box (-7) 37 512) (.box (-7) 39 512) (.box (-5) 37 512) (.box (-5) 39 512)),by decide +kernel⟩

private theorem part5n609 : Verified (leaf row5 295000 480000 889000) (-3) 33 512 :=
  ⟨(.split (.box (-7) 65 1024) (.box (-7) 67 1024) (.box (-5) 65 1024) (.box (-5) 67 1024)),by decide +kernel⟩

private theorem part5n610 : Verified (leaf row5 295000 480000 889000) (-3) 35 512 :=
  ⟨(.split (.box (-7) 69 1024) (.box (-7) 71 1024) (.box (-5) 69 1024) (.box (-5) 71 1024)),by decide +kernel⟩

private theorem part5n611 : Verified (leaf row5 295000 480000 889000) (-1) 33 512 :=
  ⟨(.split (.box (-3) 65 1024) (.box (-3) 67 1024) (.box (-1) 65 1024) (.box (-1) 67 1024)),by decide +kernel⟩

private theorem part5n612 : Verified (leaf row5 295000 480000 889000) (-1) 35 512 :=
  ⟨(.split (.box (-3) 69 1024) (.box (-3) 71 1024) (.box (-1) 69 1024) (.box (-1) 71 1024)),by decide +kernel⟩

private theorem part5n608 : Verified (leaf row5 295000 480000 889000) (-1) 17 256 :=
  branch (-1) 17 256 part5n609 part5n610 part5n611 part5n612

private theorem part5n613 : Verified (leaf row5 295000 480000 889000) (-1) 19 256 :=
  ⟨(.split (.split (.box (-7) 73 1024) (.box (-7) 75 1024) (.box (-5) 73 1024) (.box (-5) 75 1024)) (.split (.box (-7) 77 1024) (.box (-7) 79 1024) (.box (-5) 77 1024) (.box (-5) 79 1024)) (.split (.box (-3) 73 1024) (.box (-3) 75 1024) (.box (-1) 73 1024) (.box (-1) 75 1024)) (.box (-1) 39 512)),by decide +kernel⟩

private theorem part5n605 : Verified (leaf row5 295000 480000 889000) (-1) 9 128 :=
  branch (-1) 9 128 part5n606 part5n607 part5n608 part5n613

private theorem part5n615 : Verified (leaf row5 295000 480000 889000) (-3) 21 256 :=
  ⟨(.split (.box (-7) 41 512) (.box (-7) 43 512) (.box (-5) 41 512) (.box (-5) 43 512)),by decide +kernel⟩

private theorem part5n616 : Verified (leaf row5 295000 480000 889000) (-3) 23 256 :=
  ⟨(.split (.box (-7) 45 512) (.box (-7) 47 512) (.box (-5) 45 512) (.box (-5) 47 512)),by decide +kernel⟩

private theorem part5n617 : Verified (leaf row5 295000 480000 889000) (-1) 21 256 :=
  ⟨(.split (.split (.box (-7) 81 1024) (.box (-7) 83 1024) (.box (-5) 81 1024) (.box (-5) 83 1024)) (.split (.box (-7) 85 1024) (.box (-7) 87 1024) (.box (-5) 85 1024) (.box (-5) 87 1024)) (.box (-1) 41 512) (.box (-1) 43 512)),by decide +kernel⟩

private theorem part5n618 : Verified (leaf row5 295000 480000 889000) (-1) 23 256 :=
  ⟨(.split (.box (-3) 45 512) (.box (-3) 47 512) (.box (-1) 45 512) (.box (-1) 47 512)),by decide +kernel⟩

private theorem part5n614 : Verified (leaf row5 295000 480000 889000) (-1) 11 128 :=
  branch (-1) 11 128 part5n615 part5n616 part5n617 part5n618

private theorem part5n602 : Verified (leaf row5 295000 480000 889000) (-1) 5 64 :=
  branch (-1) 5 64 part5n603 part5n604 part5n605 part5n614

private theorem part5n620 : Verified (leaf row5 295000 480000 889000) (-3) 13 128 :=
  ⟨(.split (.box (-7) 25 256) (.box (-7) 27 256) (.box (-5) 25 256) (.box (-5) 27 256)),by decide +kernel⟩

private theorem part5n621 : Verified (leaf row5 295000 480000 889000) (-3) 15 128 :=
  ⟨(.box (-3) 15 128),by decide +kernel⟩

private theorem part5n622 : Verified (leaf row5 295000 480000 889000) (-1) 13 128 :=
  ⟨(.split (.split (.box (-7) 49 512) (.box (-7) 51 512) (.box (-5) 49 512) (.box (-5) 51 512)) (.split (.box (-7) 53 512) (.box (-7) 55 512) (.box (-5) 53 512) (.box (-5) 55 512)) (.split (.box (-3) 49 512) (.box (-3) 51 512) (.box (-1) 49 512) (.box (-1) 51 512)) (.box (-1) 27 256)),by decide +kernel⟩

private theorem part5n623 : Verified (leaf row5 295000 480000 889000) (-1) 15 128 :=
  ⟨(.split (.split (.box (-7) 57 512) (.box (-7) 59 512) (.box (-5) 57 512) (.box (-5) 59 512)) (.box (-3) 31 256) (.box (-1) 29 256) (.box (-1) 31 256)),by decide +kernel⟩

private theorem part5n619 : Verified (leaf row5 295000 480000 889000) (-1) 7 64 :=
  branch (-1) 7 64 part5n620 part5n621 part5n622 part5n623

private theorem part5n599 : Verified (leaf row5 295000 480000 889000) (-1) 3 32 :=
  branch (-1) 3 32 part5n600 part5n601 part5n602 part5n619

private theorem part5n175 : Verified (leaf row5 295000 480000 889000) (-1) 1 16 :=
  branch (-1) 1 16 part5n176 part5n181 part5n186 part5n599

private theorem part5n625 : Verified (leaf row5 295000 480000 889000) (-3) 5 32 :=
  ⟨(.split (.split (.box (-15) 17 128) (.box (-15) 19 128) (.box (-13) 17 128) (.box (-13) 19 128)) (.box (-7) 11 64) (.box (-5) 9 64) (.split (.box (-11) 21 128) (.box (-11) 23 128) (.box (-9) 21 128) (.box (-9) 23 128))),by decide +kernel⟩

private theorem part5n626 : Verified (leaf row5 295000 480000 889000) (-3) 7 32 :=
  ⟨(.split (.split (.box (-15) 25 128) (.box (-15) 27 128) (.box (-13) 25 128) (.box (-13) 27 128)) (.box (-7) 15 64) (.split (.box (-11) 25 128) (.box (-11) 27 128) (.box (-9) 25 128) (.box (-9) 27 128)) (.box (-5) 15 64)),by decide +kernel⟩

private theorem part5n628 : Verified (leaf row5 295000 480000 889000) (-3) 9 64 :=
  ⟨(.split (.box (-7) 17 128) (.box (-7) 19 128) (.box (-5) 17 128) (.box (-5) 19 128)),by decide +kernel⟩

private theorem part5n629 : Verified (leaf row5 295000 480000 889000) (-3) 11 64 :=
  ⟨(.box (-3) 11 64),by decide +kernel⟩

private theorem part5n630 : Verified (leaf row5 295000 480000 889000) (-1) 9 64 :=
  ⟨(.split (.box (-3) 17 128) (.box (-3) 19 128) (.split (.box (-3) 33 256) (.box (-3) 35 256) (.box (-1) 33 256) (.box (-1) 35 256)) (.box (-1) 19 128)),by decide +kernel⟩

private theorem part5n631 : Verified (leaf row5 295000 480000 889000) (-1) 11 64 :=
  ⟨(.split (.box (-3) 21 128) (.box (-3) 23 128) (.box (-1) 21 128) (.box (-1) 23 128)),by decide +kernel⟩

private theorem part5n627 : Verified (leaf row5 295000 480000 889000) (-1) 5 32 :=
  branch (-1) 5 32 part5n628 part5n629 part5n630 part5n631

private theorem part5n632 : Verified (leaf row5 295000 480000 889000) (-1) 7 32 :=
  ⟨(.split (.box (-3) 13 64) (.box (-3) 15 64) (.split (.box (-3) 25 128) (.box (-3) 27 128) (.box (-1) 25 128) (.box (-1) 27 128)) (.box (-1) 15 64)),by decide +kernel⟩

private theorem part5n624 : Verified (leaf row5 295000 480000 889000) (-1) 3 16 :=
  branch (-1) 3 16 part5n625 part5n626 part5n627 part5n632

private theorem part5n160 : Verified (leaf row5 295000 480000 889000) (-1) 1 8 :=
  branch (-1) 1 8 part5n161 part5n174 part5n175 part5n624

private theorem part5n633 : Verified (leaf row5 295000 480000 889000) (-1) 3 8 :=
  ⟨(.split (.box (-3) 5 16) (.box (-3) 7 16) (.split (.box (-3) 9 32) (.box (-3) 11 32) (.split (.box (-3) 17 64) (.box (-3) 19 64) (.box (-1) 17 64) (.box (-1) 19 64)) (.split (.box (-3) 21 64) (.box (-3) 23 64) (.box (-1) 21 64) (.box (-1) 23 64))) (.box (-1) 7 16)),by decide +kernel⟩

private theorem part5n149 : Verified (leaf row5 295000 480000 889000) (-1) 1 4 :=
  branch (-1) 1 4 part5n150 part5n159 part5n160 part5n633

private theorem part5n634 : Verified (leaf row5 295000 480000 889000) (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem part5n146 : Verified (leaf row5 295000 480000 889000) (-1) 1 2 :=
  branch (-1) 1 2 part5n147 part5n148 part5n149 part5n634

private theorem part5n636 : Verified (leaf row5 295000 480000 889000) 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem part5n638 : Verified (leaf row5 295000 480000 889000) 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem part5n640 : Verified (leaf row5 295000 480000 889000) 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem part5n642 : Verified (leaf row5 295000 480000 889000) 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem part5n644 : Verified (leaf row5 295000 480000 889000) 1 (-3) 64 :=
  ⟨(.box 1 (-3) 64),by decide +kernel⟩

private theorem part5n645 : Verified (leaf row5 295000 480000 889000) 1 (-1) 64 :=
  ⟨(.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)),by decide +kernel⟩

private theorem part5n646 : Verified (leaf row5 295000 480000 889000) 3 (-3) 64 :=
  ⟨(.box 3 (-3) 64),by decide +kernel⟩

private theorem part5n647 : Verified (leaf row5 295000 480000 889000) 3 (-1) 64 :=
  ⟨(.box 3 (-1) 64),by decide +kernel⟩

private theorem part5n643 : Verified (leaf row5 295000 480000 889000) 1 (-1) 32 :=
  branch 1 (-1) 32 part5n644 part5n645 part5n646 part5n647

private theorem part5n648 : Verified (leaf row5 295000 480000 889000) 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem part5n649 : Verified (leaf row5 295000 480000 889000) 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem part5n641 : Verified (leaf row5 295000 480000 889000) 1 (-1) 16 :=
  branch 1 (-1) 16 part5n642 part5n643 part5n648 part5n649

private theorem part5n650 : Verified (leaf row5 295000 480000 889000) 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem part5n651 : Verified (leaf row5 295000 480000 889000) 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem part5n639 : Verified (leaf row5 295000 480000 889000) 1 (-1) 8 :=
  branch 1 (-1) 8 part5n640 part5n641 part5n650 part5n651

private theorem part5n652 : Verified (leaf row5 295000 480000 889000) 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem part5n653 : Verified (leaf row5 295000 480000 889000) 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem part5n637 : Verified (leaf row5 295000 480000 889000) 1 (-1) 4 :=
  branch 1 (-1) 4 part5n638 part5n639 part5n652 part5n653

private theorem part5n654 : Verified (leaf row5 295000 480000 889000) 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem part5n655 : Verified (leaf row5 295000 480000 889000) 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem part5n635 : Verified (leaf row5 295000 480000 889000) 1 (-1) 2 :=
  branch 1 (-1) 2 part5n636 part5n637 part5n654 part5n655

private theorem part5n666 : Verified (leaf row5 295000 480000 889000) 1 1 2048 :=
  ⟨(.split (.box 1 1 4096) (.box 1 3 4096) (.box 3 1 4096) (.box 3 3 4096)),by decide +kernel⟩

private theorem part5n667 : Verified (leaf row5 295000 480000 889000) 1 3 2048 :=
  ⟨(.split (.box 1 5 4096) (.box 1 7 4096) (.box 3 5 4096) (.box 3 7 4096)),by decide +kernel⟩

private theorem part5n668 : Verified (leaf row5 295000 480000 889000) 3 1 2048 :=
  ⟨(.split (.box 5 1 4096) (.box 5 3 4096) (.box 7 1 4096) (.box 7 3 4096)),by decide +kernel⟩

private theorem part5n670 : Verified (leaf row5 295000 480000 889000) 5 5 4096 :=
  ⟨(.split (.box 9 9 8192) (.box 9 11 8192) (.box 11 9 8192) (.box 11 11 8192)),by decide +kernel⟩

private theorem part5n671 : Verified (leaf row5 295000 480000 889000) 5 7 4096 :=
  ⟨(.split (.box 9 13 8192) (.box 9 15 8192) (.split (.box 21 25 16384) (.box 21 27 16384) (.box 23 25 16384) (.box 23 27 16384)) (.split (.box 21 29 16384) (.box 21 31 16384) (.box 23 29 16384) (.box 23 31 16384))),by decide +kernel⟩

private theorem part5n672 : Verified (leaf row5 295000 480000 889000) 7 5 4096 :=
  ⟨(.split (.box 13 9 8192) (.split (.box 25 21 16384) (.box 25 23 16384) (.box 27 21 16384) (.box 27 23 16384)) (.box 15 9 8192) (.box 15 11 8192)),by decide +kernel⟩

private theorem part5n674 : Verified (leaf row5 295000 480000 889000) 13 13 8192 :=
  ⟨(.split (.box 25 25 16384) (.box 25 27 16384) (.box 27 25 16384) (.split (.box 53 53 32768) (.box 53 55 32768) (.box 55 53 32768) (.box 55 55 32768))),by decide +kernel⟩

private theorem part5n675 : Verified (leaf row5 295000 480000 889000) 13 15 8192 :=
  ⟨(.split (.box 25 29 16384) (.box 25 31 16384) (.split (.box 53 57 32768) (.box 53 59 32768) (.box 55 57 32768) (.box 55 59 32768)) (.split (.box 53 61 32768) (.box 53 63 32768) (.box 55 61 32768) (.box 55 63 32768))),by decide +kernel⟩

private theorem part5n676 : Verified (leaf row5 295000 480000 889000) 15 13 8192 :=
  ⟨(.split (.box 29 25 16384) (.split (.box 57 53 32768) (.box 57 55 32768) (.box 59 53 32768) (.box 59 55 32768)) (.box 31 25 16384) (.box 31 27 16384)),by decide +kernel⟩

private theorem part5n678 : Verified (leaf row5 295000 480000 889000) 29 29 16384 :=
  ⟨(.split (.split (.box 113 113 65536) (.box 113 115 65536) (.box 115 113 65536) (.box 115 115 65536)) (.split (.box 113 117 65536) (.box 113 119 65536) (.box 115 117 65536) (.box 115 119 65536)) (.split (.box 117 113 65536) (.box 117 115 65536) (.box 119 113 65536) (.box 119 115 65536)) (.split (.box 117 117 65536) (.box 117 119 65536) (.box 119 117 65536) (.box 119 119 65536))),by decide +kernel⟩

private theorem part5n679 : Verified (leaf row5 295000 480000 889000) 29 31 16384 :=
  ⟨(.split (.split (.box 113 121 65536) (.box 113 123 65536) (.box 115 121 65536) (.box 115 123 65536)) (.box 57 63 32768) (.split (.box 117 121 65536) (.box 117 123 65536) (.box 119 121 65536) (.box 119 123 65536)) (.box 59 63 32768)),by decide +kernel⟩

private theorem part5n680 : Verified (leaf row5 295000 480000 889000) 31 29 16384 :=
  ⟨(.split (.box 61 57 32768) (.split (.box 121 117 65536) (.box 121 119 65536) (.box 123 117 65536) (.box 123 119 65536)) (.box 63 57 32768) (.box 63 59 32768)),by decide +kernel⟩

private theorem part5n681 : Verified (leaf row5 295000 480000 889000) 31 31 16384 :=
  ⟨(.split (.box 61 61 32768) (.box 61 63 32768) (.box 63 61 32768) (.box 63 63 32768)),by decide +kernel⟩

private theorem part5n677 : Verified (leaf row5 295000 480000 889000) 15 15 8192 :=
  branch 15 15 8192 part5n678 part5n679 part5n680 part5n681

private theorem part5n673 : Verified (leaf row5 295000 480000 889000) 7 7 4096 :=
  branch 7 7 4096 part5n674 part5n675 part5n676 part5n677

private theorem part5n669 : Verified (leaf row5 295000 480000 889000) 3 3 2048 :=
  branch 3 3 2048 part5n670 part5n671 part5n672 part5n673

private theorem part5n665 : Verified (leaf row5 295000 480000 889000) 1 1 1024 :=
  branch 1 1 1024 part5n666 part5n667 part5n668 part5n669

private theorem part5n683 : Verified (leaf row5 295000 480000 889000) 1 5 2048 :=
  ⟨(.split (.box 1 9 4096) (.box 1 11 4096) (.box 3 9 4096) (.box 3 11 4096)),by decide +kernel⟩

private theorem part5n684 : Verified (leaf row5 295000 480000 889000) 1 7 2048 :=
  ⟨(.split (.box 1 13 4096) (.box 1 15 4096) (.box 3 13 4096) (.box 3 15 4096)),by decide +kernel⟩

private theorem part5n686 : Verified (leaf row5 295000 480000 889000) 5 9 4096 :=
  ⟨(.split (.box 9 17 8192) (.box 9 19 8192) (.box 11 17 8192) (.box 11 19 8192)),by decide +kernel⟩

private theorem part5n687 : Verified (leaf row5 295000 480000 889000) 5 11 4096 :=
  ⟨(.box 5 11 4096),by decide +kernel⟩

private theorem part5n688 : Verified (leaf row5 295000 480000 889000) 7 9 4096 :=
  ⟨(.split (.split (.box 25 33 16384) (.box 25 35 16384) (.box 27 33 16384) (.box 27 35 16384)) (.box 13 19 8192) (.split (.box 29 33 16384) (.box 29 35 16384) (.box 31 33 16384) (.box 31 35 16384)) (.box 15 19 8192)),by decide +kernel⟩

private theorem part5n689 : Verified (leaf row5 295000 480000 889000) 7 11 4096 :=
  ⟨(.split (.box 13 21 8192) (.box 13 23 8192) (.box 15 21 8192) (.box 15 23 8192)),by decide +kernel⟩

private theorem part5n685 : Verified (leaf row5 295000 480000 889000) 3 5 2048 :=
  branch 3 5 2048 part5n686 part5n687 part5n688 part5n689

private theorem part5n690 : Verified (leaf row5 295000 480000 889000) 3 7 2048 :=
  ⟨(.split (.box 5 13 4096) (.box 5 15 4096) (.box 7 13 4096) (.box 7 15 4096)),by decide +kernel⟩

private theorem part5n682 : Verified (leaf row5 295000 480000 889000) 1 3 1024 :=
  branch 1 3 1024 part5n683 part5n684 part5n685 part5n690

private theorem part5n691 : Verified (leaf row5 295000 480000 889000) 3 1 1024 :=
  ⟨(.split (.box 5 1 2048) (.split (.box 9 5 4096) (.split (.box 17 13 8192) (.split (.box 33 29 16384) (.box 33 31 16384) (.box 35 29 16384) (.box 35 31 16384)) (.box 19 13 8192) (.box 19 15 8192)) (.box 11 5 4096) (.box 11 7 4096)) (.box 7 1 2048) (.box 7 3 2048)),by decide +kernel⟩

private theorem part5n693 : Verified (leaf row5 295000 480000 889000) 5 5 2048 :=
  ⟨(.split (.split (.split (.box 33 33 16384) (.box 33 35 16384) (.box 35 33 16384) (.box 35 35 16384)) (.box 17 19 8192) (.box 19 17 8192) (.box 19 19 8192)) (.box 9 11 4096) (.box 11 9 4096) (.box 11 11 4096)),by decide +kernel⟩

private theorem part5n694 : Verified (leaf row5 295000 480000 889000) 5 7 2048 :=
  ⟨(.split (.box 9 13 4096) (.box 9 15 4096) (.box 11 13 4096) (.box 11 15 4096)),by decide +kernel⟩

private theorem part5n695 : Verified (leaf row5 295000 480000 889000) 7 5 2048 :=
  ⟨(.split (.box 13 9 4096) (.box 13 11 4096) (.box 15 9 4096) (.box 15 11 4096)),by decide +kernel⟩

private theorem part5n696 : Verified (leaf row5 295000 480000 889000) 7 7 2048 :=
  ⟨(.split (.box 13 13 4096) (.box 13 15 4096) (.box 15 13 4096) (.box 15 15 4096)),by decide +kernel⟩

private theorem part5n692 : Verified (leaf row5 295000 480000 889000) 3 3 1024 :=
  branch 3 3 1024 part5n693 part5n694 part5n695 part5n696

private theorem part5n664 : Verified (leaf row5 295000 480000 889000) 1 1 512 :=
  branch 1 1 512 part5n665 part5n682 part5n691 part5n692

private theorem part5n698 : Verified (leaf row5 295000 480000 889000) 1 5 1024 :=
  ⟨(.split (.split (.box 1 17 4096) (.box 1 19 4096) (.box 3 17 4096) (.box 3 19 4096)) (.split (.box 1 21 4096) (.box 1 23 4096) (.box 3 21 4096) (.box 3 23 4096)) (.box 3 9 2048) (.box 3 11 2048)),by decide +kernel⟩

private theorem part5n699 : Verified (leaf row5 295000 480000 889000) 1 7 1024 :=
  ⟨(.split (.box 1 13 2048) (.box 1 15 2048) (.box 3 13 2048) (.box 3 15 2048)),by decide +kernel⟩

private theorem part5n700 : Verified (leaf row5 295000 480000 889000) 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem part5n701 : Verified (leaf row5 295000 480000 889000) 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem part5n697 : Verified (leaf row5 295000 480000 889000) 1 3 512 :=
  branch 1 3 512 part5n698 part5n699 part5n700 part5n701

private theorem part5n702 : Verified (leaf row5 295000 480000 889000) 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.split (.box 9 5 2048) (.box 9 7 2048) (.box 11 5 2048) (.box 11 7 2048)) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem part5n703 : Verified (leaf row5 295000 480000 889000) 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.box 5 7 1024) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem part5n663 : Verified (leaf row5 295000 480000 889000) 1 1 256 :=
  branch 1 1 256 part5n664 part5n697 part5n702 part5n703

private theorem part5n706 : Verified (leaf row5 295000 480000 889000) 1 9 1024 :=
  ⟨(.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)),by decide +kernel⟩

private theorem part5n707 : Verified (leaf row5 295000 480000 889000) 1 11 1024 :=
  ⟨(.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)),by decide +kernel⟩

private theorem part5n708 : Verified (leaf row5 295000 480000 889000) 3 9 1024 :=
  ⟨(.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)),by decide +kernel⟩

private theorem part5n709 : Verified (leaf row5 295000 480000 889000) 3 11 1024 :=
  ⟨(.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048)),by decide +kernel⟩

private theorem part5n705 : Verified (leaf row5 295000 480000 889000) 1 5 512 :=
  branch 1 5 512 part5n706 part5n707 part5n708 part5n709

private theorem part5n710 : Verified (leaf row5 295000 480000 889000) 1 7 512 :=
  ⟨(.split (.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)) (.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)) (.box 3 13 1024) (.box 3 15 1024)),by decide +kernel⟩

private theorem part5n711 : Verified (leaf row5 295000 480000 889000) 3 5 512 :=
  ⟨(.split (.box 5 9 1024) (.box 5 11 1024) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem part5n712 : Verified (leaf row5 295000 480000 889000) 3 7 512 :=
  ⟨(.split (.box 5 13 1024) (.box 5 15 1024) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem part5n704 : Verified (leaf row5 295000 480000 889000) 1 3 256 :=
  branch 1 3 256 part5n705 part5n710 part5n711 part5n712

private theorem part5n713 : Verified (leaf row5 295000 480000 889000) 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem part5n714 : Verified (leaf row5 295000 480000 889000) 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.split (.box 13 9 1024) (.box 13 11 1024) (.box 15 9 1024) (.box 15 11 1024)) (.split (.box 13 13 1024) (.box 13 15 1024) (.box 15 13 1024) (.box 15 15 1024))),by decide +kernel⟩

private theorem part5n662 : Verified (leaf row5 295000 480000 889000) 1 1 128 :=
  branch 1 1 128 part5n663 part5n704 part5n713 part5n714

private theorem part5n717 : Verified (leaf row5 295000 480000 889000) 1 9 512 :=
  ⟨(.split (.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)) (.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)) (.box 3 17 1024) (.box 3 19 1024)),by decide +kernel⟩

private theorem part5n718 : Verified (leaf row5 295000 480000 889000) 1 11 512 :=
  ⟨(.split (.split (.box 1 41 2048) (.box 1 43 2048) (.box 3 41 2048) (.box 3 43 2048)) (.split (.box 1 45 2048) (.box 1 47 2048) (.box 3 45 2048) (.box 3 47 2048)) (.box 3 21 1024) (.box 3 23 1024)),by decide +kernel⟩

private theorem part5n719 : Verified (leaf row5 295000 480000 889000) 3 9 512 :=
  ⟨(.split (.box 5 17 1024) (.box 5 19 1024) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem part5n720 : Verified (leaf row5 295000 480000 889000) 3 11 512 :=
  ⟨(.split (.box 5 21 1024) (.box 5 23 1024) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem part5n716 : Verified (leaf row5 295000 480000 889000) 1 5 256 :=
  branch 1 5 256 part5n717 part5n718 part5n719 part5n720

private theorem part5n722 : Verified (leaf row5 295000 480000 889000) 1 13 512 :=
  ⟨(.split (.split (.box 1 49 2048) (.box 1 51 2048) (.box 3 49 2048) (.box 3 51 2048)) (.split (.box 1 53 2048) (.box 1 55 2048) (.box 3 53 2048) (.box 3 55 2048)) (.box 3 25 1024) (.box 3 27 1024)),by decide +kernel⟩

private theorem part5n723 : Verified (leaf row5 295000 480000 889000) 1 15 512 :=
  ⟨(.split (.split (.box 1 57 2048) (.box 1 59 2048) (.box 3 57 2048) (.box 3 59 2048)) (.split (.box 1 61 2048) (.box 1 63 2048) (.box 3 61 2048) (.box 3 63 2048)) (.box 3 29 1024) (.box 3 31 1024)),by decide +kernel⟩

private theorem part5n724 : Verified (leaf row5 295000 480000 889000) 3 13 512 :=
  ⟨(.split (.box 5 25 1024) (.box 5 27 1024) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem part5n725 : Verified (leaf row5 295000 480000 889000) 3 15 512 :=
  ⟨(.box 3 15 512),by decide +kernel⟩

private theorem part5n721 : Verified (leaf row5 295000 480000 889000) 1 7 256 :=
  branch 1 7 256 part5n722 part5n723 part5n724 part5n725

private theorem part5n726 : Verified (leaf row5 295000 480000 889000) 3 5 256 :=
  ⟨(.split (.split (.box 9 17 1024) (.box 9 19 1024) (.box 11 17 1024) (.box 11 19 1024)) (.split (.box 9 21 1024) (.box 9 23 1024) (.box 11 21 1024) (.box 11 23 1024)) (.split (.box 13 17 1024) (.box 13 19 1024) (.box 15 17 1024) (.box 15 19 1024)) (.box 7 11 512)),by decide +kernel⟩

private theorem part5n727 : Verified (leaf row5 295000 480000 889000) 3 7 256 :=
  ⟨(.box 3 7 256),by decide +kernel⟩

private theorem part5n715 : Verified (leaf row5 295000 480000 889000) 1 3 128 :=
  branch 1 3 128 part5n716 part5n721 part5n726 part5n727

private theorem part5n728 : Verified (leaf row5 295000 480000 889000) 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.split (.box 9 5 512) (.split (.box 17 13 1024) (.box 17 15 1024) (.box 19 13 1024) (.box 19 15 1024)) (.box 11 5 512) (.box 11 7 512)) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem part5n729 : Verified (leaf row5 295000 480000 889000) 3 3 128 :=
  ⟨(.split (.box 5 5 256) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem part5n661 : Verified (leaf row5 295000 480000 889000) 1 1 64 :=
  branch 1 1 64 part5n662 part5n715 part5n728 part5n729

private theorem part5n733 : Verified (leaf row5 295000 480000 889000) 1 17 512 :=
  ⟨(.split (.split (.box 1 65 2048) (.box 1 67 2048) (.box 3 65 2048) (.box 3 67 2048)) (.split (.box 1 69 2048) (.box 1 71 2048) (.box 3 69 2048) (.box 3 71 2048)) (.box 3 33 1024) (.box 3 35 1024)),by decide +kernel⟩

private theorem part5n734 : Verified (leaf row5 295000 480000 889000) 1 19 512 :=
  ⟨(.split (.split (.box 1 73 2048) (.box 1 75 2048) (.box 3 73 2048) (.box 3 75 2048)) (.split (.box 1 77 2048) (.box 1 79 2048) (.box 3 77 2048) (.box 3 79 2048)) (.box 3 37 1024) (.box 3 39 1024)),by decide +kernel⟩

private theorem part5n735 : Verified (leaf row5 295000 480000 889000) 3 17 512 :=
  ⟨(.box 3 17 512),by decide +kernel⟩

private theorem part5n736 : Verified (leaf row5 295000 480000 889000) 3 19 512 :=
  ⟨(.box 3 19 512),by decide +kernel⟩

private theorem part5n732 : Verified (leaf row5 295000 480000 889000) 1 9 256 :=
  branch 1 9 256 part5n733 part5n734 part5n735 part5n736

private theorem part5n737 : Verified (leaf row5 295000 480000 889000) 1 11 256 :=
  ⟨(.split (.split (.split (.box 1 81 2048) (.box 1 83 2048) (.box 3 81 2048) (.box 3 83 2048)) (.box 1 43 1024) (.box 3 41 1024) (.box 3 43 1024)) (.split (.box 1 45 1024) (.box 1 47 1024) (.box 3 45 1024) (.box 3 47 1024)) (.box 3 21 512) (.box 3 23 512)),by decide +kernel⟩

private theorem part5n738 : Verified (leaf row5 295000 480000 889000) 3 9 256 :=
  ⟨(.box 3 9 256),by decide +kernel⟩

private theorem part5n739 : Verified (leaf row5 295000 480000 889000) 3 11 256 :=
  ⟨(.box 3 11 256),by decide +kernel⟩

private theorem part5n731 : Verified (leaf row5 295000 480000 889000) 1 5 128 :=
  branch 1 5 128 part5n732 part5n737 part5n738 part5n739

private theorem part5n741 : Verified (leaf row5 295000 480000 889000) 1 13 256 :=
  ⟨(.split (.split (.box 1 49 1024) (.box 1 51 1024) (.box 3 49 1024) (.box 3 51 1024)) (.split (.box 1 53 1024) (.box 1 55 1024) (.box 3 53 1024) (.box 3 55 1024)) (.box 3 25 512) (.box 3 27 512)),by decide +kernel⟩

private theorem part5n742 : Verified (leaf row5 295000 480000 889000) 1 15 256 :=
  ⟨(.split (.box 1 29 512) (.box 1 31 512) (.box 3 29 512) (.box 3 31 512)),by decide +kernel⟩

private theorem part5n743 : Verified (leaf row5 295000 480000 889000) 3 13 256 :=
  ⟨(.box 3 13 256),by decide +kernel⟩

private theorem part5n744 : Verified (leaf row5 295000 480000 889000) 3 15 256 :=
  ⟨(.box 3 15 256),by decide +kernel⟩

private theorem part5n740 : Verified (leaf row5 295000 480000 889000) 1 7 128 :=
  branch 1 7 128 part5n741 part5n742 part5n743 part5n744

private theorem part5n745 : Verified (leaf row5 295000 480000 889000) 3 5 128 :=
  ⟨(.box 3 5 128),by decide +kernel⟩

private theorem part5n746 : Verified (leaf row5 295000 480000 889000) 3 7 128 :=
  ⟨(.box 3 7 128),by decide +kernel⟩

private theorem part5n730 : Verified (leaf row5 295000 480000 889000) 1 3 64 :=
  branch 1 3 64 part5n731 part5n740 part5n745 part5n746

private theorem part5n747 : Verified (leaf row5 295000 480000 889000) 3 1 64 :=
  ⟨(.split (.box 5 1 128) (.box 5 3 128) (.box 7 1 128) (.box 7 3 128)),by decide +kernel⟩

private theorem part5n748 : Verified (leaf row5 295000 480000 889000) 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem part5n660 : Verified (leaf row5 295000 480000 889000) 1 1 32 :=
  branch 1 1 32 part5n661 part5n730 part5n747 part5n748

private theorem part5n749 : Verified (leaf row5 295000 480000 889000) 1 3 32 :=
  ⟨(.split (.split (.split (.box 1 17 256) (.box 1 19 256) (.box 3 17 256) (.box 3 19 256)) (.box 1 11 128) (.box 3 9 128) (.box 3 11 128)) (.box 1 7 64) (.box 3 5 64) (.box 3 7 64)),by decide +kernel⟩

private theorem part5n750 : Verified (leaf row5 295000 480000 889000) 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem part5n751 : Verified (leaf row5 295000 480000 889000) 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem part5n659 : Verified (leaf row5 295000 480000 889000) 1 1 16 :=
  branch 1 1 16 part5n660 part5n749 part5n750 part5n751

private theorem part5n752 : Verified (leaf row5 295000 480000 889000) 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem part5n753 : Verified (leaf row5 295000 480000 889000) 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem part5n754 : Verified (leaf row5 295000 480000 889000) 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem part5n658 : Verified (leaf row5 295000 480000 889000) 1 1 8 :=
  branch 1 1 8 part5n659 part5n752 part5n753 part5n754

private theorem part5n755 : Verified (leaf row5 295000 480000 889000) 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem part5n756 : Verified (leaf row5 295000 480000 889000) 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem part5n757 : Verified (leaf row5 295000 480000 889000) 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem part5n657 : Verified (leaf row5 295000 480000 889000) 1 1 4 :=
  branch 1 1 4 part5n658 part5n755 part5n756 part5n757

private theorem part5n758 : Verified (leaf row5 295000 480000 889000) 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem part5n759 : Verified (leaf row5 295000 480000 889000) 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem part5n760 : Verified (leaf row5 295000 480000 889000) 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem part5n656 : Verified (leaf row5 295000 480000 889000) 1 1 2 :=
  branch 1 1 2 part5n657 part5n758 part5n759 part5n760

private theorem part5n0 : Verified (leaf row5 295000 480000 889000) 0 0 1 :=
  branch 0 0 1 part5n1 part5n146 part5n635 part5n656

theorem checked5 : Verified (leaf row5 295000 480000 889000) 0 0 1 := part5n0

end Page.Twin
