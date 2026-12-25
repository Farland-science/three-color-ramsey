module

public import TwinCheck

@[expose] public section

open Page.Box
namespace Page.Twin

private theorem part0n2 : Verified (leaf row0 332300 520600 937940) (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem part0n3 : Verified (leaf row0 332300 520600 937940) (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem part0n4 : Verified (leaf row0 332300 520600 937940) (-1) (-3) 4 :=
  ⟨(.box (-1) (-3) 4),by decide +kernel⟩

private theorem part0n6 : Verified (leaf row0 332300 520600 937940) (-3) (-3) 8 :=
  ⟨(.box (-3) (-3) 8),by decide +kernel⟩

private theorem part0n7 : Verified (leaf row0 332300 520600 937940) (-3) (-1) 8 :=
  ⟨(.split (.box (-7) (-3) 16) (.box (-7) (-1) 16) (.box (-5) (-3) 16) (.split (.box (-11) (-3) 32) (.box (-11) (-1) 32) (.box (-9) (-3) 32) (.split (.box (-19) (-3) 64) (.box (-19) (-1) 64) (.box (-17) (-3) 64) (.box (-17) (-1) 64)))),by decide +kernel⟩

private theorem part0n8 : Verified (leaf row0 332300 520600 937940) (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.box (-3) (-5) 16) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem part0n10 : Verified (leaf row0 332300 520600 937940) (-3) (-3) 16 :=
  ⟨(.split (.box (-7) (-7) 32) (.box (-7) (-5) 32) (.box (-5) (-7) 32) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.split (.box (-19) (-19) 128) (.box (-19) (-17) 128) (.box (-17) (-19) 128) (.box (-17) (-17) 128)))),by decide +kernel⟩

private theorem part0n12 : Verified (leaf row0 332300 520600 937940) (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.box (-15) (-5) 64) (.box (-13) (-7) 64) (.box (-13) (-5) 64)),by decide +kernel⟩

private theorem part0n13 : Verified (leaf row0 332300 520600 937940) (-7) (-1) 32 :=
  ⟨(.split (.box (-15) (-3) 64) (.box (-15) (-1) 64) (.box (-13) (-3) 64) (.box (-13) (-1) 64)),by decide +kernel⟩

private theorem part0n14 : Verified (leaf row0 332300 520600 937940) (-5) (-3) 32 :=
  ⟨(.split (.box (-11) (-7) 64) (.box (-11) (-5) 64) (.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)) (.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128))),by decide +kernel⟩

private theorem part0n16 : Verified (leaf row0 332300 520600 937940) (-11) (-3) 64 :=
  ⟨(.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)),by decide +kernel⟩

private theorem part0n17 : Verified (leaf row0 332300 520600 937940) (-11) (-1) 64 :=
  ⟨(.split (.box (-23) (-3) 128) (.box (-23) (-1) 128) (.box (-21) (-3) 128) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem part0n18 : Verified (leaf row0 332300 520600 937940) (-9) (-3) 64 :=
  ⟨(.split (.box (-19) (-7) 128) (.box (-19) (-5) 128) (.box (-17) (-7) 128) (.box (-17) (-5) 128)),by decide +kernel⟩

private theorem part0n19 : Verified (leaf row0 332300 520600 937940) (-9) (-1) 64 :=
  ⟨(.split (.box (-19) (-3) 128) (.box (-19) (-1) 128) (.box (-17) (-3) 128) (.box (-17) (-1) 128)),by decide +kernel⟩

private theorem part0n15 : Verified (leaf row0 332300 520600 937940) (-5) (-1) 32 :=
  branch (-5) (-1) 32 part0n16 part0n17 part0n18 part0n19

private theorem part0n11 : Verified (leaf row0 332300 520600 937940) (-3) (-1) 16 :=
  branch (-3) (-1) 16 part0n12 part0n13 part0n14 part0n15

private theorem part0n20 : Verified (leaf row0 332300 520600 937940) (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem part0n23 : Verified (leaf row0 332300 520600 937940) (-7) (-7) 64 :=
  ⟨(.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)),by decide +kernel⟩

private theorem part0n24 : Verified (leaf row0 332300 520600 937940) (-7) (-5) 64 :=
  ⟨(.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)),by decide +kernel⟩

private theorem part0n25 : Verified (leaf row0 332300 520600 937940) (-5) (-7) 64 :=
  ⟨(.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)),by decide +kernel⟩

private theorem part0n26 : Verified (leaf row0 332300 520600 937940) (-5) (-5) 64 :=
  ⟨(.split (.box (-11) (-11) 128) (.split (.box (-23) (-19) 256) (.box (-23) (-17) 256) (.box (-21) (-19) 256) (.box (-21) (-17) 256)) (.split (.box (-19) (-23) 256) (.box (-19) (-21) 256) (.box (-17) (-23) 256) (.box (-17) (-21) 256)) (.split (.box (-19) (-19) 256) (.box (-19) (-17) 256) (.box (-17) (-19) 256) (.box (-17) (-17) 256))),by decide +kernel⟩

private theorem part0n22 : Verified (leaf row0 332300 520600 937940) (-3) (-3) 32 :=
  branch (-3) (-3) 32 part0n23 part0n24 part0n25 part0n26

private theorem part0n28 : Verified (leaf row0 332300 520600 937940) (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.box (-15) (-5) 128) (.box (-13) (-7) 128) (.box (-13) (-5) 128)),by decide +kernel⟩

private theorem part0n29 : Verified (leaf row0 332300 520600 937940) (-7) (-1) 64 :=
  ⟨(.split (.box (-15) (-3) 128) (.box (-15) (-1) 128) (.box (-13) (-3) 128) (.box (-13) (-1) 128)),by decide +kernel⟩

private theorem part0n30 : Verified (leaf row0 332300 520600 937940) (-5) (-3) 64 :=
  ⟨(.split (.box (-11) (-7) 128) (.box (-11) (-5) 128) (.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)) (.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256))),by decide +kernel⟩

private theorem part0n31 : Verified (leaf row0 332300 520600 937940) (-5) (-1) 64 :=
  ⟨(.split (.box (-11) (-3) 128) (.box (-11) (-1) 128) (.split (.box (-19) (-7) 256) (.box (-19) (-5) 256) (.box (-17) (-7) 256) (.box (-17) (-5) 256)) (.split (.box (-19) (-3) 256) (.box (-19) (-1) 256) (.box (-17) (-3) 256) (.box (-17) (-1) 256))),by decide +kernel⟩

private theorem part0n27 : Verified (leaf row0 332300 520600 937940) (-3) (-1) 32 :=
  branch (-3) (-1) 32 part0n28 part0n29 part0n30 part0n31

private theorem part0n32 : Verified (leaf row0 332300 520600 937940) (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem part0n34 : Verified (leaf row0 332300 520600 937940) (-3) (-3) 64 :=
  ⟨(.split (.box (-7) (-7) 128) (.box (-7) (-5) 128) (.box (-5) (-7) 128) (.box (-5) (-5) 128)),by decide +kernel⟩

private theorem part0n36 : Verified (leaf row0 332300 520600 937940) (-7) (-3) 128 :=
  ⟨(.split (.box (-15) (-7) 256) (.box (-15) (-5) 256) (.box (-13) (-7) 256) (.box (-13) (-5) 256)),by decide +kernel⟩

private theorem part0n37 : Verified (leaf row0 332300 520600 937940) (-7) (-1) 128 :=
  ⟨(.split (.box (-15) (-3) 256) (.box (-15) (-1) 256) (.box (-13) (-3) 256) (.box (-13) (-1) 256)),by decide +kernel⟩

private theorem part0n38 : Verified (leaf row0 332300 520600 937940) (-5) (-3) 128 :=
  ⟨(.split (.box (-11) (-7) 256) (.box (-11) (-5) 256) (.box (-9) (-7) 256) (.box (-9) (-5) 256)),by decide +kernel⟩

private theorem part0n39 : Verified (leaf row0 332300 520600 937940) (-5) (-1) 128 :=
  ⟨(.split (.box (-11) (-3) 256) (.box (-11) (-1) 256) (.box (-9) (-3) 256) (.split (.box (-19) (-3) 512) (.box (-19) (-1) 512) (.box (-17) (-3) 512) (.box (-17) (-1) 512))),by decide +kernel⟩

private theorem part0n35 : Verified (leaf row0 332300 520600 937940) (-3) (-1) 64 :=
  branch (-3) (-1) 64 part0n36 part0n37 part0n38 part0n39

private theorem part0n40 : Verified (leaf row0 332300 520600 937940) (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.box (-7) (-9) 256) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem part0n42 : Verified (leaf row0 332300 520600 937940) (-3) (-3) 128 :=
  ⟨(.split (.box (-7) (-7) 256) (.box (-7) (-5) 256) (.box (-5) (-7) 256) (.box (-5) (-5) 256)),by decide +kernel⟩

private theorem part0n44 : Verified (leaf row0 332300 520600 937940) (-7) (-3) 256 :=
  ⟨(.box (-7) (-3) 256),by decide +kernel⟩

private theorem part0n45 : Verified (leaf row0 332300 520600 937940) (-7) (-1) 256 :=
  ⟨(.split (.box (-15) (-3) 512) (.box (-15) (-1) 512) (.box (-13) (-3) 512) (.box (-13) (-1) 512)),by decide +kernel⟩

private theorem part0n46 : Verified (leaf row0 332300 520600 937940) (-5) (-3) 256 :=
  ⟨(.split (.box (-11) (-7) 512) (.box (-11) (-5) 512) (.box (-9) (-7) 512) (.box (-9) (-5) 512)),by decide +kernel⟩

private theorem part0n47 : Verified (leaf row0 332300 520600 937940) (-5) (-1) 256 :=
  ⟨(.split (.box (-11) (-3) 512) (.split (.box (-23) (-3) 1024) (.box (-23) (-1) 1024) (.box (-21) (-3) 1024) (.box (-21) (-1) 1024)) (.box (-9) (-3) 512) (.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024))),by decide +kernel⟩

private theorem part0n43 : Verified (leaf row0 332300 520600 937940) (-3) (-1) 128 :=
  branch (-3) (-1) 128 part0n44 part0n45 part0n46 part0n47

private theorem part0n48 : Verified (leaf row0 332300 520600 937940) (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.box (-7) (-9) 512) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem part0n50 : Verified (leaf row0 332300 520600 937940) (-3) (-3) 256 :=
  ⟨(.split (.box (-7) (-7) 512) (.box (-7) (-5) 512) (.box (-5) (-7) 512) (.box (-5) (-5) 512)),by decide +kernel⟩

private theorem part0n51 : Verified (leaf row0 332300 520600 937940) (-3) (-1) 256 :=
  ⟨(.split (.box (-7) (-3) 512) (.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)) (.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)) (.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024))),by decide +kernel⟩

private theorem part0n52 : Verified (leaf row0 332300 520600 937940) (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem part0n54 : Verified (leaf row0 332300 520600 937940) (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem part0n55 : Verified (leaf row0 332300 520600 937940) (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.box (-9) (-5) 2048)) (.split (.box (-11) (-3) 2048) (.box (-11) (-1) 2048) (.box (-9) (-3) 2048) (.box (-9) (-1) 2048))),by decide +kernel⟩

private theorem part0n56 : Verified (leaf row0 332300 520600 937940) (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem part0n58 : Verified (leaf row0 332300 520600 937940) (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.box (-7) (-5) 2048) (.box (-5) (-7) 2048) (.split (.box (-11) (-11) 4096) (.box (-11) (-9) 4096) (.box (-9) (-11) 4096) (.box (-9) (-9) 4096))),by decide +kernel⟩

private theorem part0n60 : Verified (leaf row0 332300 520600 937940) (-7) (-3) 2048 :=
  ⟨(.split (.box (-15) (-7) 4096) (.box (-15) (-5) 4096) (.box (-13) (-7) 4096) (.box (-13) (-5) 4096)),by decide +kernel⟩

private theorem part0n61 : Verified (leaf row0 332300 520600 937940) (-7) (-1) 2048 :=
  ⟨(.box (-7) (-1) 2048),by decide +kernel⟩

private theorem part0n62 : Verified (leaf row0 332300 520600 937940) (-5) (-3) 2048 :=
  ⟨(.split (.box (-11) (-7) 4096) (.box (-11) (-5) 4096) (.box (-9) (-7) 4096) (.split (.box (-19) (-11) 8192) (.box (-19) (-9) 8192) (.box (-17) (-11) 8192) (.box (-17) (-9) 8192))),by decide +kernel⟩

private theorem part0n63 : Verified (leaf row0 332300 520600 937940) (-5) (-1) 2048 :=
  ⟨(.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.split (.box (-19) (-7) 8192) (.box (-19) (-5) 8192) (.split (.box (-35) (-15) 16384) (.box (-35) (-13) 16384) (.box (-33) (-15) 16384) (.box (-33) (-13) 16384)) (.box (-17) (-5) 8192)) (.split (.box (-19) (-3) 8192) (.box (-19) (-1) 8192) (.box (-17) (-3) 8192) (.box (-17) (-1) 8192))),by decide +kernel⟩

private theorem part0n59 : Verified (leaf row0 332300 520600 937940) (-3) (-1) 1024 :=
  branch (-3) (-1) 1024 part0n60 part0n61 part0n62 part0n63

private theorem part0n64 : Verified (leaf row0 332300 520600 937940) (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.split (.box (-7) (-11) 4096) (.box (-7) (-9) 4096) (.box (-5) (-11) 4096) (.box (-5) (-9) 4096)) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem part0n67 : Verified (leaf row0 332300 520600 937940) (-7) (-7) 4096 :=
  ⟨(.split (.box (-15) (-15) 8192) (.box (-15) (-13) 8192) (.box (-13) (-15) 8192) (.box (-13) (-13) 8192)),by decide +kernel⟩

private theorem part0n68 : Verified (leaf row0 332300 520600 937940) (-7) (-5) 4096 :=
  ⟨(.split (.box (-15) (-11) 8192) (.split (.box (-31) (-19) 16384) (.box (-31) (-17) 16384) (.box (-29) (-19) 16384) (.box (-29) (-17) 16384)) (.box (-13) (-11) 8192) (.split (.box (-27) (-19) 16384) (.box (-27) (-17) 16384) (.box (-25) (-19) 16384) (.box (-25) (-17) 16384))),by decide +kernel⟩

private theorem part0n69 : Verified (leaf row0 332300 520600 937940) (-5) (-7) 4096 :=
  ⟨(.box (-5) (-7) 4096),by decide +kernel⟩

private theorem part0n70 : Verified (leaf row0 332300 520600 937940) (-5) (-5) 4096 :=
  ⟨(.split (.box (-11) (-11) 8192) (.box (-11) (-9) 8192) (.box (-9) (-11) 8192) (.box (-9) (-9) 8192)),by decide +kernel⟩

private theorem part0n66 : Verified (leaf row0 332300 520600 937940) (-3) (-3) 2048 :=
  branch (-3) (-3) 2048 part0n67 part0n68 part0n69 part0n70

private theorem part0n73 : Verified (leaf row0 332300 520600 937940) (-15) (-7) 8192 :=
  ⟨(.split (.box (-31) (-15) 16384) (.box (-31) (-13) 16384) (.box (-29) (-15) 16384) (.box (-29) (-13) 16384)),by decide +kernel⟩

private theorem part0n74 : Verified (leaf row0 332300 520600 937940) (-15) (-5) 8192 :=
  ⟨(.split (.box (-31) (-11) 16384) (.box (-31) (-9) 16384) (.split (.box (-59) (-23) 32768) (.box (-59) (-21) 32768) (.box (-57) (-23) 32768) (.box (-57) (-21) 32768)) (.split (.box (-59) (-19) 32768) (.box (-59) (-17) 32768) (.box (-57) (-19) 32768) (.box (-57) (-17) 32768))),by decide +kernel⟩

private theorem part0n75 : Verified (leaf row0 332300 520600 937940) (-13) (-7) 8192 :=
  ⟨(.split (.box (-27) (-15) 16384) (.split (.box (-55) (-27) 32768) (.box (-55) (-25) 32768) (.box (-53) (-27) 32768) (.box (-53) (-25) 32768)) (.box (-25) (-15) 16384) (.box (-25) (-13) 16384)),by decide +kernel⟩

private theorem part0n77 : Verified (leaf row0 332300 520600 937940) (-27) (-11) 16384 :=
  ⟨(.split (.box (-55) (-23) 32768) (.box (-55) (-21) 32768) (.box (-53) (-23) 32768) (.box (-53) (-21) 32768)),by decide +kernel⟩

private theorem part0n78 : Verified (leaf row0 332300 520600 937940) (-27) (-9) 16384 :=
  ⟨(.split (.box (-55) (-19) 32768) (.box (-55) (-17) 32768) (.box (-53) (-19) 32768) (.box (-53) (-17) 32768)),by decide +kernel⟩

private theorem part0n79 : Verified (leaf row0 332300 520600 937940) (-25) (-11) 16384 :=
  ⟨(.split (.box (-51) (-23) 32768) (.box (-51) (-21) 32768) (.box (-49) (-23) 32768) (.box (-49) (-21) 32768)),by decide +kernel⟩

private theorem part0n80 : Verified (leaf row0 332300 520600 937940) (-25) (-9) 16384 :=
  ⟨(.split (.box (-51) (-19) 32768) (.split (.box (-103) (-35) 65536) (.box (-103) (-33) 65536) (.box (-101) (-35) 65536) (.box (-101) (-33) 65536)) (.box (-49) (-19) 32768) (.split (.box (-99) (-35) 65536) (.box (-99) (-33) 65536) (.box (-97) (-35) 65536) (.box (-97) (-33) 65536))),by decide +kernel⟩

private theorem part0n76 : Verified (leaf row0 332300 520600 937940) (-13) (-5) 8192 :=
  branch (-13) (-5) 8192 part0n77 part0n78 part0n79 part0n80

private theorem part0n72 : Verified (leaf row0 332300 520600 937940) (-7) (-3) 4096 :=
  branch (-7) (-3) 4096 part0n73 part0n74 part0n75 part0n76

private theorem part0n82 : Verified (leaf row0 332300 520600 937940) (-15) (-3) 8192 :=
  ⟨(.split (.box (-31) (-7) 16384) (.box (-31) (-5) 16384) (.box (-29) (-7) 16384) (.box (-29) (-5) 16384)),by decide +kernel⟩

private theorem part0n83 : Verified (leaf row0 332300 520600 937940) (-15) (-1) 8192 :=
  ⟨(.box (-15) (-1) 8192),by decide +kernel⟩

private theorem part0n85 : Verified (leaf row0 332300 520600 937940) (-27) (-7) 16384 :=
  ⟨(.split (.box (-55) (-15) 32768) (.box (-55) (-13) 32768) (.split (.box (-107) (-31) 65536) (.box (-107) (-29) 65536) (.box (-105) (-31) 65536) (.box (-105) (-29) 65536)) (.split (.box (-107) (-27) 65536) (.box (-107) (-25) 65536) (.box (-105) (-27) 65536) (.box (-105) (-25) 65536))),by decide +kernel⟩

private theorem part0n86 : Verified (leaf row0 332300 520600 937940) (-27) (-5) 16384 :=
  ⟨(.split (.box (-55) (-11) 32768) (.box (-55) (-9) 32768) (.box (-53) (-11) 32768) (.box (-53) (-9) 32768)),by decide +kernel⟩

private theorem part0n88 : Verified (leaf row0 332300 520600 937940) (-51) (-15) 32768 :=
  ⟨(.split (.box (-103) (-31) 65536) (.box (-103) (-29) 65536) (.box (-101) (-31) 65536) (.box (-101) (-29) 65536)),by decide +kernel⟩

private theorem part0n89 : Verified (leaf row0 332300 520600 937940) (-51) (-13) 32768 :=
  ⟨(.split (.box (-103) (-27) 65536) (.box (-103) (-25) 65536) (.box (-101) (-27) 65536) (.split (.box (-203) (-51) 131072) (.box (-203) (-49) 131072) (.box (-201) (-51) 131072) (.box (-201) (-49) 131072))),by decide +kernel⟩

private theorem part0n90 : Verified (leaf row0 332300 520600 937940) (-49) (-15) 32768 :=
  ⟨(.split (.box (-99) (-31) 65536) (.box (-99) (-29) 65536) (.box (-97) (-31) 65536) (.box (-97) (-29) 65536)),by decide +kernel⟩

private theorem part0n91 : Verified (leaf row0 332300 520600 937940) (-49) (-13) 32768 :=
  ⟨(.split (.split (.box (-199) (-55) 131072) (.box (-199) (-53) 131072) (.box (-197) (-55) 131072) (.box (-197) (-53) 131072)) (.box (-99) (-25) 65536) (.box (-97) (-27) 65536) (.split (.box (-195) (-51) 131072) (.box (-195) (-49) 131072) (.box (-193) (-51) 131072) (.box (-193) (-49) 131072))),by decide +kernel⟩

private theorem part0n87 : Verified (leaf row0 332300 520600 937940) (-25) (-7) 16384 :=
  branch (-25) (-7) 16384 part0n88 part0n89 part0n90 part0n91

private theorem part0n93 : Verified (leaf row0 332300 520600 937940) (-51) (-11) 32768 :=
  ⟨(.split (.box (-103) (-23) 65536) (.box (-103) (-21) 65536) (.box (-101) (-23) 65536) (.box (-101) (-21) 65536)),by decide +kernel⟩

private theorem part0n94 : Verified (leaf row0 332300 520600 937940) (-51) (-9) 32768 :=
  ⟨(.box (-51) (-9) 32768),by decide +kernel⟩

private theorem part0n96 : Verified (leaf row0 332300 520600 937940) (-99) (-23) 65536 :=
  ⟨(.split (.box (-199) (-47) 131072) (.box (-199) (-45) 131072) (.box (-197) (-47) 131072) (.box (-197) (-45) 131072)),by decide +kernel⟩

private theorem part0n97 : Verified (leaf row0 332300 520600 937940) (-99) (-21) 65536 :=
  ⟨(.split (.box (-199) (-43) 131072) (.box (-199) (-41) 131072) (.box (-197) (-43) 131072) (.box (-197) (-41) 131072)),by decide +kernel⟩

private theorem part0n98 : Verified (leaf row0 332300 520600 937940) (-97) (-23) 65536 :=
  ⟨(.split (.box (-195) (-47) 131072) (.box (-195) (-45) 131072) (.box (-193) (-47) 131072) (.box (-193) (-45) 131072)),by decide +kernel⟩

private theorem part0n99 : Verified (leaf row0 332300 520600 937940) (-97) (-21) 65536 :=
  ⟨(.split (.box (-195) (-43) 131072) (.box (-195) (-41) 131072) (.box (-193) (-43) 131072) (.box (-193) (-41) 131072)),by decide +kernel⟩

private theorem part0n95 : Verified (leaf row0 332300 520600 937940) (-49) (-11) 32768 :=
  branch (-49) (-11) 32768 part0n96 part0n97 part0n98 part0n99

private theorem part0n100 : Verified (leaf row0 332300 520600 937940) (-49) (-9) 32768 :=
  ⟨(.split (.box (-99) (-19) 65536) (.box (-99) (-17) 65536) (.split (.box (-195) (-39) 131072) (.box (-195) (-37) 131072) (.box (-193) (-39) 131072) (.box (-193) (-37) 131072)) (.split (.box (-195) (-35) 131072) (.box (-195) (-33) 131072) (.box (-193) (-35) 131072) (.box (-193) (-33) 131072))),by decide +kernel⟩

private theorem part0n92 : Verified (leaf row0 332300 520600 937940) (-25) (-5) 16384 :=
  branch (-25) (-5) 16384 part0n93 part0n94 part0n95 part0n100

private theorem part0n84 : Verified (leaf row0 332300 520600 937940) (-13) (-3) 8192 :=
  branch (-13) (-3) 8192 part0n85 part0n86 part0n87 part0n92

private theorem part0n101 : Verified (leaf row0 332300 520600 937940) (-13) (-1) 8192 :=
  ⟨(.split (.box (-27) (-3) 16384) (.box (-27) (-1) 16384) (.split (.box (-51) (-7) 32768) (.box (-51) (-5) 32768) (.split (.box (-99) (-15) 65536) (.box (-99) (-13) 65536) (.box (-97) (-15) 65536) (.box (-97) (-13) 65536)) (.box (-49) (-5) 32768)) (.split (.box (-51) (-3) 32768) (.box (-51) (-1) 32768) (.box (-49) (-3) 32768) (.box (-49) (-1) 32768))),by decide +kernel⟩

private theorem part0n81 : Verified (leaf row0 332300 520600 937940) (-7) (-1) 4096 :=
  branch (-7) (-1) 4096 part0n82 part0n83 part0n84 part0n101

private theorem part0n102 : Verified (leaf row0 332300 520600 937940) (-5) (-3) 4096 :=
  ⟨(.split (.box (-11) (-7) 8192) (.split (.box (-23) (-11) 16384) (.split (.box (-47) (-19) 32768) (.box (-47) (-17) 32768) (.box (-45) (-19) 32768) (.box (-45) (-17) 32768)) (.box (-21) (-11) 16384) (.box (-21) (-9) 16384)) (.box (-9) (-7) 8192) (.box (-9) (-5) 8192)),by decide +kernel⟩

private theorem part0n105 : Verified (leaf row0 332300 520600 937940) (-23) (-7) 16384 :=
  ⟨(.split (.box (-47) (-15) 32768) (.split (.box (-95) (-27) 65536) (.box (-95) (-25) 65536) (.box (-93) (-27) 65536) (.box (-93) (-25) 65536)) (.box (-45) (-15) 32768) (.box (-45) (-13) 32768)),by decide +kernel⟩

private theorem part0n107 : Verified (leaf row0 332300 520600 937940) (-47) (-11) 32768 :=
  ⟨(.split (.split (.box (-191) (-47) 131072) (.box (-191) (-45) 131072) (.box (-189) (-47) 131072) (.box (-189) (-45) 131072)) (.split (.box (-191) (-43) 131072) (.box (-191) (-41) 131072) (.box (-189) (-43) 131072) (.box (-189) (-41) 131072)) (.box (-93) (-23) 65536) (.box (-93) (-21) 65536)),by decide +kernel⟩

private theorem part0n109 : Verified (leaf row0 332300 520600 937940) (-95) (-19) 65536 :=
  ⟨(.split (.box (-191) (-39) 131072) (.box (-191) (-37) 131072) (.box (-189) (-39) 131072) (.box (-189) (-37) 131072)),by decide +kernel⟩

private theorem part0n110 : Verified (leaf row0 332300 520600 937940) (-95) (-17) 65536 :=
  ⟨(.split (.box (-191) (-35) 131072) (.box (-191) (-33) 131072) (.box (-189) (-35) 131072) (.box (-189) (-33) 131072)),by decide +kernel⟩

private theorem part0n111 : Verified (leaf row0 332300 520600 937940) (-93) (-19) 65536 :=
  ⟨(.split (.box (-187) (-39) 131072) (.box (-187) (-37) 131072) (.box (-185) (-39) 131072) (.box (-185) (-37) 131072)),by decide +kernel⟩

private theorem part0n112 : Verified (leaf row0 332300 520600 937940) (-93) (-17) 65536 :=
  ⟨(.split (.box (-187) (-35) 131072) (.box (-187) (-33) 131072) (.box (-185) (-35) 131072) (.box (-185) (-33) 131072)),by decide +kernel⟩

private theorem part0n108 : Verified (leaf row0 332300 520600 937940) (-47) (-9) 32768 :=
  branch (-47) (-9) 32768 part0n109 part0n110 part0n111 part0n112

private theorem part0n113 : Verified (leaf row0 332300 520600 937940) (-45) (-11) 32768 :=
  ⟨(.split (.box (-91) (-23) 65536) (.box (-91) (-21) 65536) (.box (-89) (-23) 65536) (.box (-89) (-21) 65536)),by decide +kernel⟩

private theorem part0n114 : Verified (leaf row0 332300 520600 937940) (-45) (-9) 32768 :=
  ⟨(.split (.box (-91) (-19) 65536) (.box (-91) (-17) 65536) (.box (-89) (-19) 65536) (.box (-89) (-17) 65536)),by decide +kernel⟩

private theorem part0n106 : Verified (leaf row0 332300 520600 937940) (-23) (-5) 16384 :=
  branch (-23) (-5) 16384 part0n107 part0n108 part0n113 part0n114

private theorem part0n115 : Verified (leaf row0 332300 520600 937940) (-21) (-7) 16384 :=
  ⟨(.box (-21) (-7) 16384),by decide +kernel⟩

private theorem part0n116 : Verified (leaf row0 332300 520600 937940) (-21) (-5) 16384 :=
  ⟨(.split (.box (-43) (-11) 32768) (.box (-43) (-9) 32768) (.box (-41) (-11) 32768) (.box (-41) (-9) 32768)),by decide +kernel⟩

private theorem part0n104 : Verified (leaf row0 332300 520600 937940) (-11) (-3) 8192 :=
  branch (-11) (-3) 8192 part0n105 part0n106 part0n115 part0n116

private theorem part0n119 : Verified (leaf row0 332300 520600 937940) (-47) (-7) 32768 :=
  ⟨(.split (.split (.box (-191) (-31) 131072) (.box (-191) (-29) 131072) (.box (-189) (-31) 131072) (.box (-189) (-29) 131072)) (.box (-95) (-13) 65536) (.box (-93) (-15) 65536) (.split (.box (-187) (-27) 131072) (.box (-187) (-25) 131072) (.box (-185) (-27) 131072) (.box (-185) (-25) 131072))),by decide +kernel⟩

private theorem part0n120 : Verified (leaf row0 332300 520600 937940) (-47) (-5) 32768 :=
  ⟨(.split (.box (-95) (-11) 65536) (.box (-95) (-9) 65536) (.box (-93) (-11) 65536) (.box (-93) (-9) 65536)),by decide +kernel⟩

private theorem part0n121 : Verified (leaf row0 332300 520600 937940) (-45) (-7) 32768 :=
  ⟨(.split (.split (.box (-183) (-31) 131072) (.box (-183) (-29) 131072) (.box (-181) (-31) 131072) (.box (-181) (-29) 131072)) (.box (-91) (-13) 65536) (.box (-89) (-15) 65536) (.box (-89) (-13) 65536)),by decide +kernel⟩

private theorem part0n122 : Verified (leaf row0 332300 520600 937940) (-45) (-5) 32768 :=
  ⟨(.split (.box (-91) (-11) 65536) (.box (-91) (-9) 65536) (.box (-89) (-11) 65536) (.box (-89) (-9) 65536)),by decide +kernel⟩

private theorem part0n118 : Verified (leaf row0 332300 520600 937940) (-23) (-3) 16384 :=
  branch (-23) (-3) 16384 part0n119 part0n120 part0n121 part0n122

private theorem part0n123 : Verified (leaf row0 332300 520600 937940) (-23) (-1) 16384 :=
  ⟨(.split (.split (.box (-95) (-7) 65536) (.box (-95) (-5) 65536) (.box (-93) (-7) 65536) (.box (-93) (-5) 65536)) (.box (-47) (-1) 32768) (.split (.box (-91) (-7) 65536) (.box (-91) (-5) 65536) (.box (-89) (-7) 65536) (.box (-89) (-5) 65536)) (.split (.box (-91) (-3) 65536) (.box (-91) (-1) 65536) (.box (-89) (-3) 65536) (.box (-89) (-1) 65536))),by decide +kernel⟩

private theorem part0n124 : Verified (leaf row0 332300 520600 937940) (-21) (-3) 16384 :=
  ⟨(.split (.split (.box (-87) (-15) 65536) (.box (-87) (-13) 65536) (.box (-85) (-15) 65536) (.box (-85) (-13) 65536)) (.split (.box (-87) (-11) 65536) (.box (-87) (-9) 65536) (.box (-85) (-11) 65536) (.box (-85) (-9) 65536)) (.box (-41) (-7) 32768) (.box (-41) (-5) 32768)),by decide +kernel⟩

private theorem part0n126 : Verified (leaf row0 332300 520600 937940) (-43) (-3) 32768 :=
  ⟨(.split (.box (-87) (-7) 65536) (.box (-87) (-5) 65536) (.box (-85) (-7) 65536) (.box (-85) (-5) 65536)),by decide +kernel⟩

private theorem part0n127 : Verified (leaf row0 332300 520600 937940) (-43) (-1) 32768 :=
  ⟨(.split (.box (-87) (-3) 65536) (.box (-87) (-1) 65536) (.box (-85) (-3) 65536) (.box (-85) (-1) 65536)),by decide +kernel⟩

private theorem part0n128 : Verified (leaf row0 332300 520600 937940) (-41) (-3) 32768 :=
  ⟨(.split (.box (-83) (-7) 65536) (.box (-83) (-5) 65536) (.box (-81) (-7) 65536) (.box (-81) (-5) 65536)),by decide +kernel⟩

private theorem part0n129 : Verified (leaf row0 332300 520600 937940) (-41) (-1) 32768 :=
  ⟨(.split (.box (-83) (-3) 65536) (.box (-83) (-1) 65536) (.box (-81) (-3) 65536) (.box (-81) (-1) 65536)),by decide +kernel⟩

private theorem part0n125 : Verified (leaf row0 332300 520600 937940) (-21) (-1) 16384 :=
  branch (-21) (-1) 16384 part0n126 part0n127 part0n128 part0n129

private theorem part0n117 : Verified (leaf row0 332300 520600 937940) (-11) (-1) 8192 :=
  branch (-11) (-1) 8192 part0n118 part0n123 part0n124 part0n125

private theorem part0n130 : Verified (leaf row0 332300 520600 937940) (-9) (-3) 8192 :=
  ⟨(.split (.box (-19) (-7) 16384) (.box (-19) (-5) 16384) (.box (-17) (-7) 16384) (.box (-17) (-5) 16384)),by decide +kernel⟩

private theorem part0n131 : Verified (leaf row0 332300 520600 937940) (-9) (-1) 8192 :=
  ⟨(.split (.box (-19) (-3) 16384) (.split (.box (-39) (-3) 32768) (.box (-39) (-1) 32768) (.box (-37) (-3) 32768) (.box (-37) (-1) 32768)) (.box (-17) (-3) 16384) (.box (-17) (-1) 16384)),by decide +kernel⟩

private theorem part0n103 : Verified (leaf row0 332300 520600 937940) (-5) (-1) 4096 :=
  branch (-5) (-1) 4096 part0n104 part0n117 part0n130 part0n131

private theorem part0n71 : Verified (leaf row0 332300 520600 937940) (-3) (-1) 2048 :=
  branch (-3) (-1) 2048 part0n72 part0n81 part0n102 part0n103

private theorem part0n132 : Verified (leaf row0 332300 520600 937940) (-1) (-3) 2048 :=
  ⟨(.split (.box (-3) (-7) 4096) (.box (-3) (-5) 4096) (.box (-1) (-7) 4096) (.box (-1) (-5) 4096)),by decide +kernel⟩

private theorem part0n133 : Verified (leaf row0 332300 520600 937940) (-1) (-1) 2048 :=
  ⟨(.split (.box (-3) (-3) 4096) (.split (.box (-7) (-3) 8192) (.box (-7) (-1) 8192) (.box (-5) (-3) 8192) (.box (-5) (-1) 8192)) (.box (-1) (-3) 4096) (.box (-1) (-1) 4096)),by decide +kernel⟩

private theorem part0n65 : Verified (leaf row0 332300 520600 937940) (-1) (-1) 1024 :=
  branch (-1) (-1) 1024 part0n66 part0n71 part0n132 part0n133

private theorem part0n57 : Verified (leaf row0 332300 520600 937940) (-1) (-1) 512 :=
  branch (-1) (-1) 512 part0n58 part0n59 part0n64 part0n65

private theorem part0n53 : Verified (leaf row0 332300 520600 937940) (-1) (-1) 256 :=
  branch (-1) (-1) 256 part0n54 part0n55 part0n56 part0n57

private theorem part0n49 : Verified (leaf row0 332300 520600 937940) (-1) (-1) 128 :=
  branch (-1) (-1) 128 part0n50 part0n51 part0n52 part0n53

private theorem part0n41 : Verified (leaf row0 332300 520600 937940) (-1) (-1) 64 :=
  branch (-1) (-1) 64 part0n42 part0n43 part0n48 part0n49

private theorem part0n33 : Verified (leaf row0 332300 520600 937940) (-1) (-1) 32 :=
  branch (-1) (-1) 32 part0n34 part0n35 part0n40 part0n41

private theorem part0n21 : Verified (leaf row0 332300 520600 937940) (-1) (-1) 16 :=
  branch (-1) (-1) 16 part0n22 part0n27 part0n32 part0n33

private theorem part0n9 : Verified (leaf row0 332300 520600 937940) (-1) (-1) 8 :=
  branch (-1) (-1) 8 part0n10 part0n11 part0n20 part0n21

private theorem part0n5 : Verified (leaf row0 332300 520600 937940) (-1) (-1) 4 :=
  branch (-1) (-1) 4 part0n6 part0n7 part0n8 part0n9

private theorem part0n1 : Verified (leaf row0 332300 520600 937940) (-1) (-1) 2 :=
  branch (-1) (-1) 2 part0n2 part0n3 part0n4 part0n5

private theorem part0n135 : Verified (leaf row0 332300 520600 937940) (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem part0n136 : Verified (leaf row0 332300 520600 937940) (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem part0n138 : Verified (leaf row0 332300 520600 937940) (-3) 1 8 :=
  ⟨(.split (.box (-7) 1 16) (.box (-7) 3 16) (.split (.split (.box (-23) 1 64) (.box (-23) 3 64) (.box (-21) 1 64) (.box (-21) 3 64)) (.box (-11) 3 32) (.split (.box (-19) 1 64) (.box (-19) 3 64) (.box (-17) 1 64) (.box (-17) 3 64)) (.box (-9) 3 32)) (.box (-5) 3 16)),by decide +kernel⟩

private theorem part0n139 : Verified (leaf row0 332300 520600 937940) (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem part0n142 : Verified (leaf row0 332300 520600 937940) (-7) 1 32 :=
  ⟨(.split (.box (-15) 1 64) (.box (-15) 3 64) (.box (-13) 1 64) (.split (.box (-27) 5 128) (.box (-27) 7 128) (.box (-25) 5 128) (.box (-25) 7 128))),by decide +kernel⟩

private theorem part0n143 : Verified (leaf row0 332300 520600 937940) (-7) 3 32 :=
  ⟨(.split (.split (.box (-31) 9 128) (.box (-31) 11 128) (.box (-29) 9 128) (.box (-29) 11 128)) (.box (-15) 7 64) (.split (.box (-27) 9 128) (.box (-27) 11 128) (.box (-25) 9 128) (.box (-25) 11 128)) (.split (.box (-27) 13 128) (.box (-27) 15 128) (.box (-25) 13 128) (.box (-25) 15 128))),by decide +kernel⟩

private theorem part0n145 : Verified (leaf row0 332300 520600 937940) (-11) 1 64 :=
  ⟨(.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)),by decide +kernel⟩

private theorem part0n146 : Verified (leaf row0 332300 520600 937940) (-11) 3 64 :=
  ⟨(.split (.box (-23) 5 128) (.box (-23) 7 128) (.box (-21) 5 128) (.box (-21) 7 128)),by decide +kernel⟩

private theorem part0n147 : Verified (leaf row0 332300 520600 937940) (-9) 1 64 :=
  ⟨(.split (.box (-19) 1 128) (.box (-19) 3 128) (.box (-17) 1 128) (.box (-17) 3 128)),by decide +kernel⟩

private theorem part0n148 : Verified (leaf row0 332300 520600 937940) (-9) 3 64 :=
  ⟨(.split (.box (-19) 5 128) (.box (-19) 7 128) (.box (-17) 5 128) (.box (-17) 7 128)),by decide +kernel⟩

private theorem part0n144 : Verified (leaf row0 332300 520600 937940) (-5) 1 32 :=
  branch (-5) 1 32 part0n145 part0n146 part0n147 part0n148

private theorem part0n150 : Verified (leaf row0 332300 520600 937940) (-11) 5 64 :=
  ⟨(.split (.box (-23) 9 128) (.box (-23) 11 128) (.box (-21) 9 128) (.box (-21) 11 128)),by decide +kernel⟩

private theorem part0n151 : Verified (leaf row0 332300 520600 937940) (-11) 7 64 :=
  ⟨(.split (.box (-23) 13 128) (.box (-23) 15 128) (.box (-21) 13 128) (.box (-21) 15 128)),by decide +kernel⟩

private theorem part0n152 : Verified (leaf row0 332300 520600 937940) (-9) 5 64 :=
  ⟨(.split (.box (-19) 9 128) (.box (-19) 11 128) (.box (-17) 9 128) (.box (-17) 11 128)),by decide +kernel⟩

private theorem part0n153 : Verified (leaf row0 332300 520600 937940) (-9) 7 64 :=
  ⟨(.split (.box (-19) 13 128) (.box (-19) 15 128) (.box (-17) 13 128) (.box (-17) 15 128)),by decide +kernel⟩

private theorem part0n149 : Verified (leaf row0 332300 520600 937940) (-5) 3 32 :=
  branch (-5) 3 32 part0n150 part0n151 part0n152 part0n153

private theorem part0n141 : Verified (leaf row0 332300 520600 937940) (-3) 1 16 :=
  branch (-3) 1 16 part0n142 part0n143 part0n144 part0n149

private theorem part0n154 : Verified (leaf row0 332300 520600 937940) (-3) 3 16 :=
  ⟨(.split (.box (-7) 5 32) (.box (-7) 7 32) (.split (.box (-11) 9 64) (.box (-11) 11 64) (.box (-9) 9 64) (.box (-9) 11 64)) (.box (-5) 7 32)),by decide +kernel⟩

private theorem part0n157 : Verified (leaf row0 332300 520600 937940) (-7) 1 64 :=
  ⟨(.split (.box (-15) 1 128) (.box (-15) 3 128) (.box (-13) 1 128) (.box (-13) 3 128)),by decide +kernel⟩

private theorem part0n158 : Verified (leaf row0 332300 520600 937940) (-7) 3 64 :=
  ⟨(.split (.box (-15) 5 128) (.box (-15) 7 128) (.box (-13) 5 128) (.box (-13) 7 128)),by decide +kernel⟩

private theorem part0n159 : Verified (leaf row0 332300 520600 937940) (-5) 1 64 :=
  ⟨(.split (.box (-11) 1 128) (.box (-11) 3 128) (.split (.box (-19) 1 256) (.box (-19) 3 256) (.box (-17) 1 256) (.box (-17) 3 256)) (.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256))),by decide +kernel⟩

private theorem part0n160 : Verified (leaf row0 332300 520600 937940) (-5) 3 64 :=
  ⟨(.split (.box (-11) 5 128) (.box (-11) 7 128) (.split (.box (-19) 9 256) (.box (-19) 11 256) (.box (-17) 9 256) (.box (-17) 11 256)) (.split (.box (-19) 13 256) (.box (-19) 15 256) (.box (-17) 13 256) (.box (-17) 15 256))),by decide +kernel⟩

private theorem part0n156 : Verified (leaf row0 332300 520600 937940) (-3) 1 32 :=
  branch (-3) 1 32 part0n157 part0n158 part0n159 part0n160

private theorem part0n162 : Verified (leaf row0 332300 520600 937940) (-7) 5 64 :=
  ⟨(.split (.box (-15) 9 128) (.box (-15) 11 128) (.box (-13) 9 128) (.box (-13) 11 128)),by decide +kernel⟩

private theorem part0n163 : Verified (leaf row0 332300 520600 937940) (-7) 7 64 :=
  ⟨(.split (.box (-15) 13 128) (.box (-15) 15 128) (.box (-13) 13 128) (.box (-13) 15 128)),by decide +kernel⟩

private theorem part0n164 : Verified (leaf row0 332300 520600 937940) (-5) 5 64 :=
  ⟨(.split (.box (-11) 9 128) (.box (-11) 11 128) (.box (-9) 9 128) (.box (-9) 11 128)),by decide +kernel⟩

private theorem part0n165 : Verified (leaf row0 332300 520600 937940) (-5) 7 64 :=
  ⟨(.split (.box (-11) 13 128) (.box (-11) 15 128) (.box (-9) 13 128) (.box (-9) 15 128)),by decide +kernel⟩

private theorem part0n161 : Verified (leaf row0 332300 520600 937940) (-3) 3 32 :=
  branch (-3) 3 32 part0n162 part0n163 part0n164 part0n165

private theorem part0n168 : Verified (leaf row0 332300 520600 937940) (-7) 1 128 :=
  ⟨(.split (.box (-15) 1 256) (.box (-15) 3 256) (.box (-13) 1 256) (.box (-13) 3 256)),by decide +kernel⟩

private theorem part0n169 : Verified (leaf row0 332300 520600 937940) (-7) 3 128 :=
  ⟨(.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)),by decide +kernel⟩

private theorem part0n171 : Verified (leaf row0 332300 520600 937940) (-11) 1 256 :=
  ⟨(.split (.box (-23) 1 512) (.box (-23) 3 512) (.box (-21) 1 512) (.box (-21) 3 512)),by decide +kernel⟩

private theorem part0n172 : Verified (leaf row0 332300 520600 937940) (-11) 3 256 :=
  ⟨(.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)),by decide +kernel⟩

private theorem part0n173 : Verified (leaf row0 332300 520600 937940) (-9) 1 256 :=
  ⟨(.split (.box (-19) 1 512) (.box (-19) 3 512) (.split (.box (-35) 1 1024) (.box (-35) 3 1024) (.box (-33) 1 1024) (.box (-33) 3 1024)) (.split (.box (-35) 5 1024) (.box (-35) 7 1024) (.box (-33) 5 1024) (.box (-33) 7 1024))),by decide +kernel⟩

private theorem part0n174 : Verified (leaf row0 332300 520600 937940) (-9) 3 256 :=
  ⟨(.split (.box (-19) 5 512) (.box (-19) 7 512) (.split (.box (-35) 9 1024) (.box (-35) 11 1024) (.box (-33) 9 1024) (.box (-33) 11 1024)) (.box (-17) 7 512)),by decide +kernel⟩

private theorem part0n170 : Verified (leaf row0 332300 520600 937940) (-5) 1 128 :=
  branch (-5) 1 128 part0n171 part0n172 part0n173 part0n174

private theorem part0n175 : Verified (leaf row0 332300 520600 937940) (-5) 3 128 :=
  ⟨(.split (.split (.box (-23) 9 512) (.box (-23) 11 512) (.box (-21) 9 512) (.box (-21) 11 512)) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.box (-9) 7 256)),by decide +kernel⟩

private theorem part0n167 : Verified (leaf row0 332300 520600 937940) (-3) 1 64 :=
  branch (-3) 1 64 part0n168 part0n169 part0n170 part0n175

private theorem part0n177 : Verified (leaf row0 332300 520600 937940) (-7) 5 128 :=
  ⟨(.split (.box (-15) 9 256) (.box (-15) 11 256) (.box (-13) 9 256) (.box (-13) 11 256)),by decide +kernel⟩

private theorem part0n178 : Verified (leaf row0 332300 520600 937940) (-7) 7 128 :=
  ⟨(.split (.box (-15) 13 256) (.box (-15) 15 256) (.box (-13) 13 256) (.box (-13) 15 256)),by decide +kernel⟩

private theorem part0n179 : Verified (leaf row0 332300 520600 937940) (-5) 5 128 :=
  ⟨(.split (.box (-11) 9 256) (.box (-11) 11 256) (.box (-9) 9 256) (.box (-9) 11 256)),by decide +kernel⟩

private theorem part0n180 : Verified (leaf row0 332300 520600 937940) (-5) 7 128 :=
  ⟨(.split (.box (-11) 13 256) (.box (-11) 15 256) (.box (-9) 13 256) (.box (-9) 15 256)),by decide +kernel⟩

private theorem part0n176 : Verified (leaf row0 332300 520600 937940) (-3) 3 64 :=
  branch (-3) 3 64 part0n177 part0n178 part0n179 part0n180

private theorem part0n184 : Verified (leaf row0 332300 520600 937940) (-15) 1 512 :=
  ⟨(.split (.box (-31) 1 1024) (.box (-31) 3 1024) (.box (-29) 1 1024) (.split (.box (-59) 5 2048) (.box (-59) 7 2048) (.box (-57) 5 2048) (.box (-57) 7 2048))),by decide +kernel⟩

private theorem part0n186 : Verified (leaf row0 332300 520600 937940) (-31) 5 1024 :=
  ⟨(.split (.box (-63) 9 2048) (.box (-63) 11 2048) (.box (-61) 9 2048) (.box (-61) 11 2048)),by decide +kernel⟩

private theorem part0n187 : Verified (leaf row0 332300 520600 937940) (-31) 7 1024 :=
  ⟨(.split (.box (-63) 13 2048) (.box (-63) 15 2048) (.box (-61) 13 2048) (.box (-61) 15 2048)),by decide +kernel⟩

private theorem part0n189 : Verified (leaf row0 332300 520600 937940) (-59) 9 2048 :=
  ⟨(.box (-59) 9 2048),by decide +kernel⟩

private theorem part0n190 : Verified (leaf row0 332300 520600 937940) (-59) 11 2048 :=
  ⟨(.split (.box (-119) 21 4096) (.box (-119) 23 4096) (.box (-117) 21 4096) (.box (-117) 23 4096)),by decide +kernel⟩

private theorem part0n191 : Verified (leaf row0 332300 520600 937940) (-57) 9 2048 :=
  ⟨(.split (.box (-115) 17 4096) (.box (-115) 19 4096) (.box (-113) 17 4096) (.box (-113) 19 4096)),by decide +kernel⟩

private theorem part0n192 : Verified (leaf row0 332300 520600 937940) (-57) 11 2048 :=
  ⟨(.split (.box (-115) 21 4096) (.box (-115) 23 4096) (.box (-113) 21 4096) (.split (.box (-227) 45 8192) (.box (-227) 47 8192) (.box (-225) 45 8192) (.box (-225) 47 8192))),by decide +kernel⟩

private theorem part0n188 : Verified (leaf row0 332300 520600 937940) (-29) 5 1024 :=
  branch (-29) 5 1024 part0n189 part0n190 part0n191 part0n192

private theorem part0n193 : Verified (leaf row0 332300 520600 937940) (-29) 7 1024 :=
  ⟨(.split (.split (.box (-119) 25 4096) (.box (-119) 27 4096) (.box (-117) 25 4096) (.box (-117) 27 4096)) (.box (-59) 15 2048) (.split (.box (-115) 25 4096) (.box (-115) 27 4096) (.split (.box (-227) 49 8192) (.box (-227) 51 8192) (.box (-225) 49 8192) (.box (-225) 51 8192)) (.box (-113) 27 4096)) (.box (-57) 15 2048)),by decide +kernel⟩

private theorem part0n185 : Verified (leaf row0 332300 520600 937940) (-15) 3 512 :=
  branch (-15) 3 512 part0n186 part0n187 part0n188 part0n193

private theorem part0n194 : Verified (leaf row0 332300 520600 937940) (-13) 1 512 :=
  ⟨(.split (.box (-27) 1 1024) (.split (.box (-55) 5 2048) (.box (-55) 7 2048) (.box (-53) 5 2048) (.box (-53) 7 2048)) (.box (-25) 1 1024) (.split (.box (-51) 5 2048) (.box (-51) 7 2048) (.box (-49) 5 2048) (.box (-49) 7 2048))),by decide +kernel⟩

private theorem part0n197 : Verified (leaf row0 332300 520600 937940) (-55) 9 2048 :=
  ⟨(.split (.box (-111) 17 4096) (.box (-111) 19 4096) (.box (-109) 17 4096) (.box (-109) 19 4096)),by decide +kernel⟩

private theorem part0n199 : Verified (leaf row0 332300 520600 937940) (-111) 21 4096 :=
  ⟨(.split (.box (-223) 41 8192) (.box (-223) 43 8192) (.box (-221) 41 8192) (.box (-221) 43 8192)),by decide +kernel⟩

private theorem part0n201 : Verified (leaf row0 332300 520600 937940) (-223) 45 8192 :=
  ⟨(.split (.box (-447) 89 16384) (.box (-447) 91 16384) (.box (-445) 89 16384) (.box (-445) 91 16384)),by decide +kernel⟩

private theorem part0n202 : Verified (leaf row0 332300 520600 937940) (-223) 47 8192 :=
  ⟨(.split (.box (-447) 93 16384) (.box (-447) 95 16384) (.box (-445) 93 16384) (.box (-445) 95 16384)),by decide +kernel⟩

private theorem part0n203 : Verified (leaf row0 332300 520600 937940) (-221) 45 8192 :=
  ⟨(.split (.box (-443) 89 16384) (.box (-443) 91 16384) (.box (-441) 89 16384) (.split (.box (-883) 181 32768) (.box (-883) 183 32768) (.box (-881) 181 32768) (.box (-881) 183 32768))),by decide +kernel⟩

private theorem part0n205 : Verified (leaf row0 332300 520600 937940) (-443) 93 16384 :=
  ⟨(.split (.box (-887) 185 32768) (.box (-887) 187 32768) (.box (-885) 185 32768) (.box (-885) 187 32768)),by decide +kernel⟩

private theorem part0n206 : Verified (leaf row0 332300 520600 937940) (-443) 95 16384 :=
  ⟨(.split (.box (-887) 189 32768) (.box (-887) 191 32768) (.box (-885) 189 32768) (.box (-885) 191 32768)),by decide +kernel⟩

private theorem part0n208 : Verified (leaf row0 332300 520600 937940) (-883) 185 32768 :=
  ⟨(.split (.box (-1767) 369 65536) (.box (-1767) 371 65536) (.box (-1765) 369 65536) (.box (-1765) 371 65536)),by decide +kernel⟩

private theorem part0n209 : Verified (leaf row0 332300 520600 937940) (-883) 187 32768 :=
  ⟨(.split (.box (-1767) 373 65536) (.box (-1767) 375 65536) (.split (.box (-3531) 745 131072) (.box (-3531) 747 131072) (.box (-3529) 745 131072) (.box (-3529) 747 131072)) (.box (-1765) 375 65536)),by decide +kernel⟩

private theorem part0n210 : Verified (leaf row0 332300 520600 937940) (-881) 185 32768 :=
  ⟨(.split (.box (-1763) 369 65536) (.split (.box (-3527) 741 131072) (.box (-3527) 743 131072) (.box (-3525) 741 131072) (.box (-3525) 743 131072)) (.box (-1761) 369 65536) (.split (.box (-3523) 741 131072) (.box (-3523) 743 131072) (.box (-3521) 741 131072) (.box (-3521) 743 131072))),by decide +kernel⟩

private theorem part0n212 : Verified (leaf row0 332300 520600 937940) (-1763) 373 65536 :=
  ⟨(.split (.box (-3527) 745 131072) (.box (-3527) 747 131072) (.box (-3525) 745 131072) (.box (-3525) 747 131072)),by decide +kernel⟩

private theorem part0n213 : Verified (leaf row0 332300 520600 937940) (-1763) 375 65536 :=
  ⟨(.split (.box (-3527) 749 131072) (.box (-3527) 751 131072) (.box (-3525) 749 131072) (.box (-3525) 751 131072)),by decide +kernel⟩

private theorem part0n215 : Verified (leaf row0 332300 520600 937940) (-3523) 745 131072 :=
  ⟨(.split (.box (-7047) 1489 262144) (.box (-7047) 1491 262144) (.box (-7045) 1489 262144) (.box (-7045) 1491 262144)),by decide +kernel⟩

private theorem part0n216 : Verified (leaf row0 332300 520600 937940) (-3523) 747 131072 :=
  ⟨(.split (.box (-7047) 1493 262144) (.box (-7047) 1495 262144) (.box (-7045) 1493 262144) (.box (-7045) 1495 262144)),by decide +kernel⟩

private theorem part0n217 : Verified (leaf row0 332300 520600 937940) (-3521) 745 131072 :=
  ⟨(.split (.box (-7043) 1489 262144) (.box (-7043) 1491 262144) (.box (-7041) 1489 262144) (.box (-7041) 1491 262144)),by decide +kernel⟩

private theorem part0n218 : Verified (leaf row0 332300 520600 937940) (-3521) 747 131072 :=
  ⟨(.split (.box (-7043) 1493 262144) (.box (-7043) 1495 262144) (.box (-7041) 1493 262144) (.box (-7041) 1495 262144)),by decide +kernel⟩

private theorem part0n214 : Verified (leaf row0 332300 520600 937940) (-1761) 373 65536 :=
  branch (-1761) 373 65536 part0n215 part0n216 part0n217 part0n218

private theorem part0n219 : Verified (leaf row0 332300 520600 937940) (-1761) 375 65536 :=
  ⟨(.split (.box (-3523) 749 131072) (.box (-3523) 751 131072) (.split (.box (-7043) 1497 262144) (.box (-7043) 1499 262144) (.box (-7041) 1497 262144) (.box (-7041) 1499 262144)) (.box (-3521) 751 131072)),by decide +kernel⟩

private theorem part0n211 : Verified (leaf row0 332300 520600 937940) (-881) 187 32768 :=
  branch (-881) 187 32768 part0n212 part0n213 part0n214 part0n219

private theorem part0n207 : Verified (leaf row0 332300 520600 937940) (-441) 93 16384 :=
  branch (-441) 93 16384 part0n208 part0n209 part0n210 part0n211

private theorem part0n220 : Verified (leaf row0 332300 520600 937940) (-441) 95 16384 :=
  ⟨(.split (.split (.box (-1767) 377 65536) (.box (-1767) 379 65536) (.box (-1765) 377 65536) (.box (-1765) 379 65536)) (.box (-883) 191 32768) (.split (.box (-1763) 377 65536) (.box (-1763) 379 65536) (.box (-1761) 377 65536) (.box (-1761) 379 65536)) (.box (-881) 191 32768)),by decide +kernel⟩

private theorem part0n204 : Verified (leaf row0 332300 520600 937940) (-221) 47 8192 :=
  branch (-221) 47 8192 part0n205 part0n206 part0n207 part0n220

private theorem part0n200 : Verified (leaf row0 332300 520600 937940) (-111) 23 4096 :=
  branch (-111) 23 4096 part0n201 part0n202 part0n203 part0n204

private theorem part0n221 : Verified (leaf row0 332300 520600 937940) (-109) 21 4096 :=
  ⟨(.split (.box (-219) 41 8192) (.box (-219) 43 8192) (.box (-217) 41 8192) (.box (-217) 43 8192)),by decide +kernel⟩

private theorem part0n223 : Verified (leaf row0 332300 520600 937940) (-219) 45 8192 :=
  ⟨(.split (.box (-439) 89 16384) (.split (.box (-879) 181 32768) (.box (-879) 183 32768) (.box (-877) 181 32768) (.box (-877) 183 32768)) (.box (-437) 89 16384) (.split (.box (-875) 181 32768) (.box (-875) 183 32768) (.box (-873) 181 32768) (.box (-873) 183 32768))),by decide +kernel⟩

private theorem part0n226 : Verified (leaf row0 332300 520600 937940) (-879) 185 32768 :=
  ⟨(.split (.box (-1759) 369 65536) (.split (.box (-3519) 741 131072) (.box (-3519) 743 131072) (.box (-3517) 741 131072) (.box (-3517) 743 131072)) (.box (-1757) 369 65536) (.box (-1757) 371 65536)),by decide +kernel⟩

private theorem part0n228 : Verified (leaf row0 332300 520600 937940) (-1759) 373 65536 :=
  ⟨(.split (.split (.box (-7039) 1489 262144) (.box (-7039) 1491 262144) (.box (-7037) 1489 262144) (.box (-7037) 1491 262144)) (.split (.box (-7039) 1493 262144) (.box (-7039) 1495 262144) (.box (-7037) 1493 262144) (.box (-7037) 1495 262144)) (.box (-3517) 745 131072) (.box (-3517) 747 131072)),by decide +kernel⟩

private theorem part0n229 : Verified (leaf row0 332300 520600 937940) (-1759) 375 65536 :=
  ⟨(.split (.box (-3519) 749 131072) (.box (-3519) 751 131072) (.box (-3517) 749 131072) (.box (-3517) 751 131072)),by decide +kernel⟩

private theorem part0n230 : Verified (leaf row0 332300 520600 937940) (-1757) 373 65536 :=
  ⟨(.split (.box (-3515) 745 131072) (.box (-3515) 747 131072) (.box (-3513) 745 131072) (.box (-3513) 747 131072)),by decide +kernel⟩

private theorem part0n231 : Verified (leaf row0 332300 520600 937940) (-1757) 375 65536 :=
  ⟨(.box (-1757) 375 65536),by decide +kernel⟩

private theorem part0n227 : Verified (leaf row0 332300 520600 937940) (-879) 187 32768 :=
  branch (-879) 187 32768 part0n228 part0n229 part0n230 part0n231

private theorem part0n232 : Verified (leaf row0 332300 520600 937940) (-877) 185 32768 :=
  ⟨(.split (.box (-1755) 369 65536) (.box (-1755) 371 65536) (.box (-1753) 369 65536) (.box (-1753) 371 65536)),by decide +kernel⟩

private theorem part0n233 : Verified (leaf row0 332300 520600 937940) (-877) 187 32768 :=
  ⟨(.split (.box (-1755) 373 65536) (.box (-1755) 375 65536) (.box (-1753) 373 65536) (.box (-1753) 375 65536)),by decide +kernel⟩

private theorem part0n225 : Verified (leaf row0 332300 520600 937940) (-439) 93 16384 :=
  branch (-439) 93 16384 part0n226 part0n227 part0n232 part0n233

private theorem part0n234 : Verified (leaf row0 332300 520600 937940) (-439) 95 16384 :=
  ⟨(.split (.split (.box (-1759) 377 65536) (.box (-1759) 379 65536) (.box (-1757) 377 65536) (.box (-1757) 379 65536)) (.box (-879) 191 32768) (.box (-877) 189 32768) (.box (-877) 191 32768)),by decide +kernel⟩

private theorem part0n235 : Verified (leaf row0 332300 520600 937940) (-437) 93 16384 :=
  ⟨(.split (.box (-875) 185 32768) (.box (-875) 187 32768) (.box (-873) 185 32768) (.box (-873) 187 32768)),by decide +kernel⟩

private theorem part0n236 : Verified (leaf row0 332300 520600 937940) (-437) 95 16384 :=
  ⟨(.split (.box (-875) 189 32768) (.box (-875) 191 32768) (.box (-873) 189 32768) (.box (-873) 191 32768)),by decide +kernel⟩

private theorem part0n224 : Verified (leaf row0 332300 520600 937940) (-219) 47 8192 :=
  branch (-219) 47 8192 part0n225 part0n234 part0n235 part0n236

private theorem part0n237 : Verified (leaf row0 332300 520600 937940) (-217) 45 8192 :=
  ⟨(.split (.box (-435) 89 16384) (.box (-435) 91 16384) (.box (-433) 89 16384) (.box (-433) 91 16384)),by decide +kernel⟩

private theorem part0n238 : Verified (leaf row0 332300 520600 937940) (-217) 47 8192 :=
  ⟨(.split (.box (-435) 93 16384) (.box (-435) 95 16384) (.box (-433) 93 16384) (.box (-433) 95 16384)),by decide +kernel⟩

private theorem part0n222 : Verified (leaf row0 332300 520600 937940) (-109) 23 4096 :=
  branch (-109) 23 4096 part0n223 part0n224 part0n237 part0n238

private theorem part0n198 : Verified (leaf row0 332300 520600 937940) (-55) 11 2048 :=
  branch (-55) 11 2048 part0n199 part0n200 part0n221 part0n222

private theorem part0n239 : Verified (leaf row0 332300 520600 937940) (-53) 9 2048 :=
  ⟨(.split (.box (-107) 17 4096) (.box (-107) 19 4096) (.box (-105) 17 4096) (.box (-105) 19 4096)),by decide +kernel⟩

private theorem part0n240 : Verified (leaf row0 332300 520600 937940) (-53) 11 2048 :=
  ⟨(.split (.split (.box (-215) 41 8192) (.box (-215) 43 8192) (.box (-213) 41 8192) (.box (-213) 43 8192)) (.split (.box (-215) 45 8192) (.box (-215) 47 8192) (.box (-213) 45 8192) (.box (-213) 47 8192)) (.box (-105) 21 4096) (.box (-105) 23 4096)),by decide +kernel⟩

private theorem part0n196 : Verified (leaf row0 332300 520600 937940) (-27) 5 1024 :=
  branch (-27) 5 1024 part0n197 part0n198 part0n239 part0n240

private theorem part0n243 : Verified (leaf row0 332300 520600 937940) (-111) 25 4096 :=
  ⟨(.split (.split (.box (-447) 97 16384) (.box (-447) 99 16384) (.box (-445) 97 16384) (.box (-445) 99 16384)) (.box (-223) 51 8192) (.split (.box (-443) 97 16384) (.box (-443) 99 16384) (.box (-441) 97 16384) (.box (-441) 99 16384)) (.box (-221) 51 8192)),by decide +kernel⟩

private theorem part0n244 : Verified (leaf row0 332300 520600 937940) (-111) 27 4096 :=
  ⟨(.box (-111) 27 4096),by decide +kernel⟩

private theorem part0n245 : Verified (leaf row0 332300 520600 937940) (-109) 25 4096 :=
  ⟨(.split (.split (.box (-439) 97 16384) (.box (-439) 99 16384) (.box (-437) 97 16384) (.box (-437) 99 16384)) (.box (-219) 51 8192) (.box (-217) 49 8192) (.box (-217) 51 8192)),by decide +kernel⟩

private theorem part0n246 : Verified (leaf row0 332300 520600 937940) (-109) 27 4096 :=
  ⟨(.box (-109) 27 4096),by decide +kernel⟩

private theorem part0n242 : Verified (leaf row0 332300 520600 937940) (-55) 13 2048 :=
  branch (-55) 13 2048 part0n243 part0n244 part0n245 part0n246

private theorem part0n247 : Verified (leaf row0 332300 520600 937940) (-55) 15 2048 :=
  ⟨(.box (-55) 15 2048),by decide +kernel⟩

private theorem part0n248 : Verified (leaf row0 332300 520600 937940) (-53) 13 2048 :=
  ⟨(.split (.split (.box (-215) 49 8192) (.box (-215) 51 8192) (.box (-213) 49 8192) (.box (-213) 51 8192)) (.box (-107) 27 4096) (.box (-105) 25 4096) (.box (-105) 27 4096)),by decide +kernel⟩

private theorem part0n249 : Verified (leaf row0 332300 520600 937940) (-53) 15 2048 :=
  ⟨(.box (-53) 15 2048),by decide +kernel⟩

private theorem part0n241 : Verified (leaf row0 332300 520600 937940) (-27) 7 1024 :=
  branch (-27) 7 1024 part0n242 part0n247 part0n248 part0n249

private theorem part0n250 : Verified (leaf row0 332300 520600 937940) (-25) 5 1024 :=
  ⟨(.split (.box (-51) 9 2048) (.split (.box (-103) 21 4096) (.box (-103) 23 4096) (.box (-101) 21 4096) (.box (-101) 23 4096)) (.box (-49) 9 2048) (.box (-49) 11 2048)),by decide +kernel⟩

private theorem part0n251 : Verified (leaf row0 332300 520600 937940) (-25) 7 1024 :=
  ⟨(.split (.box (-51) 13 2048) (.box (-51) 15 2048) (.box (-49) 13 2048) (.box (-49) 15 2048)),by decide +kernel⟩

private theorem part0n195 : Verified (leaf row0 332300 520600 937940) (-13) 3 512 :=
  branch (-13) 3 512 part0n196 part0n241 part0n250 part0n251

private theorem part0n183 : Verified (leaf row0 332300 520600 937940) (-7) 1 256 :=
  branch (-7) 1 256 part0n184 part0n185 part0n194 part0n195

private theorem part0n252 : Verified (leaf row0 332300 520600 937940) (-7) 3 256 :=
  ⟨(.split (.split (.box (-31) 9 1024) (.box (-31) 11 1024) (.box (-29) 9 1024) (.box (-29) 11 1024)) (.box (-15) 7 512) (.split (.box (-27) 9 1024) (.box (-27) 11 1024) (.box (-25) 9 1024) (.box (-25) 11 1024)) (.box (-13) 7 512)),by decide +kernel⟩

private theorem part0n253 : Verified (leaf row0 332300 520600 937940) (-5) 1 256 :=
  ⟨(.split (.split (.box (-23) 1 1024) (.box (-23) 3 1024) (.box (-21) 1 1024) (.box (-21) 3 1024)) (.split (.box (-23) 5 1024) (.box (-23) 7 1024) (.box (-21) 5 1024) (.box (-21) 7 1024)) (.box (-9) 1 512) (.split (.box (-19) 5 1024) (.box (-19) 7 1024) (.box (-17) 5 1024) (.box (-17) 7 1024))),by decide +kernel⟩

private theorem part0n254 : Verified (leaf row0 332300 520600 937940) (-5) 3 256 :=
  ⟨(.split (.box (-11) 5 512) (.box (-11) 7 512) (.box (-9) 5 512) (.box (-9) 7 512)),by decide +kernel⟩

private theorem part0n182 : Verified (leaf row0 332300 520600 937940) (-3) 1 128 :=
  branch (-3) 1 128 part0n183 part0n252 part0n253 part0n254

private theorem part0n255 : Verified (leaf row0 332300 520600 937940) (-3) 3 128 :=
  ⟨(.split (.box (-7) 5 256) (.box (-7) 7 256) (.box (-5) 5 256) (.box (-5) 7 256)),by decide +kernel⟩

private theorem part0n257 : Verified (leaf row0 332300 520600 937940) (-3) 1 256 :=
  ⟨(.split (.box (-7) 1 512) (.box (-7) 3 512) (.box (-5) 1 512) (.box (-5) 3 512)),by decide +kernel⟩

private theorem part0n258 : Verified (leaf row0 332300 520600 937940) (-3) 3 256 :=
  ⟨(.split (.box (-7) 5 512) (.box (-7) 7 512) (.box (-5) 5 512) (.box (-5) 7 512)),by decide +kernel⟩

private theorem part0n260 : Verified (leaf row0 332300 520600 937940) (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem part0n261 : Verified (leaf row0 332300 520600 937940) (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem part0n263 : Verified (leaf row0 332300 520600 937940) (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem part0n264 : Verified (leaf row0 332300 520600 937940) (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem part0n267 : Verified (leaf row0 332300 520600 937940) (-7) 1 4096 :=
  ⟨(.split (.box (-15) 1 8192) (.box (-15) 3 8192) (.split (.box (-27) 1 16384) (.box (-27) 3 16384) (.box (-25) 1 16384) (.box (-25) 3 16384)) (.box (-13) 3 8192)),by decide +kernel⟩

private theorem part0n268 : Verified (leaf row0 332300 520600 937940) (-7) 3 4096 :=
  ⟨(.split (.box (-15) 5 8192) (.box (-15) 7 8192) (.box (-13) 5 8192) (.box (-13) 7 8192)),by decide +kernel⟩

private theorem part0n271 : Verified (leaf row0 332300 520600 937940) (-23) 1 16384 :=
  ⟨(.split (.box (-47) 1 32768) (.box (-47) 3 32768) (.box (-45) 1 32768) (.box (-45) 3 32768)),by decide +kernel⟩

private theorem part0n272 : Verified (leaf row0 332300 520600 937940) (-23) 3 16384 :=
  ⟨(.box (-23) 3 16384),by decide +kernel⟩

private theorem part0n273 : Verified (leaf row0 332300 520600 937940) (-21) 1 16384 :=
  ⟨(.split (.split (.box (-87) 1 65536) (.box (-87) 3 65536) (.box (-85) 1 65536) (.box (-85) 3 65536)) (.box (-43) 3 32768) (.box (-41) 1 32768) (.box (-41) 3 32768)),by decide +kernel⟩

private theorem part0n274 : Verified (leaf row0 332300 520600 937940) (-21) 3 16384 :=
  ⟨(.split (.box (-43) 5 32768) (.box (-43) 7 32768) (.box (-41) 5 32768) (.box (-41) 7 32768)),by decide +kernel⟩

private theorem part0n270 : Verified (leaf row0 332300 520600 937940) (-11) 1 8192 :=
  branch (-11) 1 8192 part0n271 part0n272 part0n273 part0n274

private theorem part0n275 : Verified (leaf row0 332300 520600 937940) (-11) 3 8192 :=
  ⟨(.split (.box (-23) 5 16384) (.box (-23) 7 16384) (.split (.box (-43) 9 32768) (.box (-43) 11 32768) (.box (-41) 9 32768) (.box (-41) 11 32768)) (.box (-21) 7 16384)),by decide +kernel⟩

private theorem part0n276 : Verified (leaf row0 332300 520600 937940) (-9) 1 8192 :=
  ⟨(.split (.split (.box (-39) 1 32768) (.box (-39) 3 32768) (.box (-37) 1 32768) (.box (-37) 3 32768)) (.split (.box (-39) 5 32768) (.box (-39) 7 32768) (.box (-37) 5 32768) (.box (-37) 7 32768)) (.box (-17) 1 16384) (.split (.box (-35) 5 32768) (.box (-35) 7 32768) (.box (-33) 5 32768) (.box (-33) 7 32768))),by decide +kernel⟩

private theorem part0n278 : Verified (leaf row0 332300 520600 937940) (-19) 5 16384 :=
  ⟨(.split (.box (-39) 9 32768) (.box (-39) 11 32768) (.box (-37) 9 32768) (.box (-37) 11 32768)),by decide +kernel⟩

private theorem part0n279 : Verified (leaf row0 332300 520600 937940) (-19) 7 16384 :=
  ⟨(.split (.box (-39) 13 32768) (.box (-39) 15 32768) (.box (-37) 13 32768) (.box (-37) 15 32768)),by decide +kernel⟩

private theorem part0n280 : Verified (leaf row0 332300 520600 937940) (-17) 5 16384 :=
  ⟨(.split (.box (-35) 9 32768) (.box (-35) 11 32768) (.box (-33) 9 32768) (.box (-33) 11 32768)),by decide +kernel⟩

private theorem part0n281 : Verified (leaf row0 332300 520600 937940) (-17) 7 16384 :=
  ⟨(.split (.box (-35) 13 32768) (.box (-35) 15 32768) (.box (-33) 13 32768) (.box (-33) 15 32768)),by decide +kernel⟩

private theorem part0n277 : Verified (leaf row0 332300 520600 937940) (-9) 3 8192 :=
  branch (-9) 3 8192 part0n278 part0n279 part0n280 part0n281

private theorem part0n269 : Verified (leaf row0 332300 520600 937940) (-5) 1 4096 :=
  branch (-5) 1 4096 part0n270 part0n275 part0n276 part0n277

private theorem part0n283 : Verified (leaf row0 332300 520600 937940) (-11) 5 8192 :=
  ⟨(.split (.box (-23) 9 16384) (.box (-23) 11 16384) (.box (-21) 9 16384) (.box (-21) 11 16384)),by decide +kernel⟩

private theorem part0n284 : Verified (leaf row0 332300 520600 937940) (-11) 7 8192 :=
  ⟨(.box (-11) 7 8192),by decide +kernel⟩

private theorem part0n285 : Verified (leaf row0 332300 520600 937940) (-9) 5 8192 :=
  ⟨(.split (.split (.box (-39) 17 32768) (.box (-39) 19 32768) (.box (-37) 17 32768) (.box (-37) 19 32768)) (.box (-19) 11 16384) (.split (.box (-35) 17 32768) (.box (-35) 19 32768) (.box (-33) 17 32768) (.box (-33) 19 32768)) (.split (.box (-35) 21 32768) (.box (-35) 23 32768) (.box (-33) 21 32768) (.box (-33) 23 32768))),by decide +kernel⟩

private theorem part0n286 : Verified (leaf row0 332300 520600 937940) (-9) 7 8192 :=
  ⟨(.split (.box (-19) 13 16384) (.box (-19) 15 16384) (.split (.box (-35) 25 32768) (.box (-35) 27 32768) (.box (-33) 25 32768) (.box (-33) 27 32768)) (.box (-17) 15 16384)),by decide +kernel⟩

private theorem part0n282 : Verified (leaf row0 332300 520600 937940) (-5) 3 4096 :=
  branch (-5) 3 4096 part0n283 part0n284 part0n285 part0n286

private theorem part0n266 : Verified (leaf row0 332300 520600 937940) (-3) 1 2048 :=
  branch (-3) 1 2048 part0n267 part0n268 part0n269 part0n282

private theorem part0n287 : Verified (leaf row0 332300 520600 937940) (-3) 3 2048 :=
  ⟨(.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.split (.box (-11) 9 8192) (.box (-11) 11 8192) (.split (.box (-19) 17 16384) (.box (-19) 19 16384) (.box (-17) 17 16384) (.box (-17) 19 16384)) (.box (-9) 11 8192)) (.split (.box (-11) 13 8192) (.box (-11) 15 8192) (.box (-9) 13 8192) (.box (-9) 15 8192))),by decide +kernel⟩

private theorem part0n289 : Verified (leaf row0 332300 520600 937940) (-3) 1 4096 :=
  ⟨(.split (.split (.box (-15) 1 16384) (.box (-15) 3 16384) (.box (-13) 1 16384) (.box (-13) 3 16384)) (.split (.box (-15) 5 16384) (.split (.box (-31) 13 32768) (.box (-31) 15 32768) (.box (-29) 13 32768) (.box (-29) 15 32768)) (.box (-13) 5 16384) (.box (-13) 7 16384)) (.box (-5) 1 8192) (.box (-5) 3 8192)),by decide +kernel⟩

private theorem part0n291 : Verified (leaf row0 332300 520600 937940) (-7) 5 8192 :=
  ⟨(.split (.split (.box (-31) 17 32768) (.box (-31) 19 32768) (.box (-29) 17 32768) (.box (-29) 19 32768)) (.split (.box (-31) 21 32768) (.box (-31) 23 32768) (.box (-29) 21 32768) (.box (-29) 23 32768)) (.box (-13) 9 16384) (.split (.box (-27) 21 32768) (.box (-27) 23 32768) (.box (-25) 21 32768) (.box (-25) 23 32768))),by decide +kernel⟩

private theorem part0n293 : Verified (leaf row0 332300 520600 937940) (-15) 13 16384 :=
  ⟨(.split (.box (-31) 25 32768) (.box (-31) 27 32768) (.box (-29) 25 32768) (.box (-29) 27 32768)),by decide +kernel⟩

private theorem part0n294 : Verified (leaf row0 332300 520600 937940) (-15) 15 16384 :=
  ⟨(.split (.box (-31) 29 32768) (.box (-31) 31 32768) (.box (-29) 29 32768) (.box (-29) 31 32768)),by decide +kernel⟩

private theorem part0n295 : Verified (leaf row0 332300 520600 937940) (-13) 13 16384 :=
  ⟨(.split (.box (-27) 25 32768) (.box (-27) 27 32768) (.box (-25) 25 32768) (.box (-25) 27 32768)),by decide +kernel⟩

private theorem part0n296 : Verified (leaf row0 332300 520600 937940) (-13) 15 16384 :=
  ⟨(.split (.box (-27) 29 32768) (.box (-27) 31 32768) (.box (-25) 29 32768) (.box (-25) 31 32768)),by decide +kernel⟩

private theorem part0n292 : Verified (leaf row0 332300 520600 937940) (-7) 7 8192 :=
  branch (-7) 7 8192 part0n293 part0n294 part0n295 part0n296

private theorem part0n297 : Verified (leaf row0 332300 520600 937940) (-5) 5 8192 :=
  ⟨(.split (.box (-11) 9 16384) (.box (-11) 11 16384) (.box (-9) 9 16384) (.box (-9) 11 16384)),by decide +kernel⟩

private theorem part0n298 : Verified (leaf row0 332300 520600 937940) (-5) 7 8192 :=
  ⟨(.split (.split (.box (-23) 25 32768) (.box (-23) 27 32768) (.box (-21) 25 32768) (.box (-21) 27 32768)) (.split (.box (-23) 29 32768) (.box (-23) 31 32768) (.box (-21) 29 32768) (.box (-21) 31 32768)) (.box (-9) 13 16384) (.box (-9) 15 16384)),by decide +kernel⟩

private theorem part0n290 : Verified (leaf row0 332300 520600 937940) (-3) 3 4096 :=
  branch (-3) 3 4096 part0n291 part0n292 part0n297 part0n298

private theorem part0n299 : Verified (leaf row0 332300 520600 937940) (-1) 1 4096 :=
  ⟨(.box (-1) 1 4096),by decide +kernel⟩

private theorem part0n300 : Verified (leaf row0 332300 520600 937940) (-1) 3 4096 :=
  ⟨(.split (.box (-3) 5 8192) (.box (-3) 7 8192) (.box (-1) 5 8192) (.box (-1) 7 8192)),by decide +kernel⟩

private theorem part0n288 : Verified (leaf row0 332300 520600 937940) (-1) 1 2048 :=
  branch (-1) 1 2048 part0n289 part0n290 part0n299 part0n300

private theorem part0n303 : Verified (leaf row0 332300 520600 937940) (-7) 9 8192 :=
  ⟨(.split (.split (.box (-31) 33 32768) (.box (-31) 35 32768) (.box (-29) 33 32768) (.box (-29) 35 32768)) (.box (-15) 19 16384) (.split (.box (-27) 33 32768) (.box (-27) 35 32768) (.box (-25) 33 32768) (.box (-25) 35 32768)) (.split (.box (-27) 37 32768) (.box (-27) 39 32768) (.box (-25) 37 32768) (.box (-25) 39 32768))),by decide +kernel⟩

private theorem part0n304 : Verified (leaf row0 332300 520600 937940) (-7) 11 8192 :=
  ⟨(.split (.box (-15) 21 16384) (.box (-15) 23 16384) (.split (.box (-27) 41 32768) (.box (-27) 43 32768) (.box (-25) 41 32768) (.box (-25) 43 32768)) (.box (-13) 23 16384)),by decide +kernel⟩

private theorem part0n306 : Verified (leaf row0 332300 520600 937940) (-11) 17 16384 :=
  ⟨(.split (.box (-23) 33 32768) (.box (-23) 35 32768) (.box (-21) 33 32768) (.box (-21) 35 32768)),by decide +kernel⟩

private theorem part0n307 : Verified (leaf row0 332300 520600 937940) (-11) 19 16384 :=
  ⟨(.split (.box (-23) 37 32768) (.split (.box (-47) 77 65536) (.box (-47) 79 65536) (.box (-45) 77 65536) (.box (-45) 79 65536)) (.split (.box (-43) 73 65536) (.box (-43) 75 65536) (.box (-41) 73 65536) (.box (-41) 75 65536)) (.split (.box (-43) 77 65536) (.box (-43) 79 65536) (.box (-41) 77 65536) (.box (-41) 79 65536))),by decide +kernel⟩

private theorem part0n308 : Verified (leaf row0 332300 520600 937940) (-9) 17 16384 :=
  ⟨(.split (.box (-19) 33 32768) (.box (-19) 35 32768) (.box (-17) 33 32768) (.box (-17) 35 32768)),by decide +kernel⟩

private theorem part0n309 : Verified (leaf row0 332300 520600 937940) (-9) 19 16384 :=
  ⟨(.split (.box (-19) 37 32768) (.box (-19) 39 32768) (.box (-17) 37 32768) (.box (-17) 39 32768)),by decide +kernel⟩

private theorem part0n305 : Verified (leaf row0 332300 520600 937940) (-5) 9 8192 :=
  branch (-5) 9 8192 part0n306 part0n307 part0n308 part0n309

private theorem part0n311 : Verified (leaf row0 332300 520600 937940) (-11) 21 16384 :=
  ⟨(.split (.split (.box (-47) 81 65536) (.box (-47) 83 65536) (.box (-45) 81 65536) (.box (-45) 83 65536)) (.box (-23) 43 32768) (.split (.box (-43) 81 65536) (.box (-43) 83 65536) (.box (-41) 81 65536) (.box (-41) 83 65536)) (.split (.box (-43) 85 65536) (.box (-43) 87 65536) (.box (-41) 85 65536) (.box (-41) 87 65536))),by decide +kernel⟩

private theorem part0n312 : Verified (leaf row0 332300 520600 937940) (-11) 23 16384 :=
  ⟨(.split (.box (-23) 45 32768) (.box (-23) 47 32768) (.split (.box (-43) 89 65536) (.box (-43) 91 65536) (.box (-41) 89 65536) (.box (-41) 91 65536)) (.split (.box (-43) 93 65536) (.box (-43) 95 65536) (.box (-41) 93 65536) (.box (-41) 95 65536))),by decide +kernel⟩

private theorem part0n313 : Verified (leaf row0 332300 520600 937940) (-9) 21 16384 :=
  ⟨(.split (.split (.box (-39) 81 65536) (.box (-39) 83 65536) (.box (-37) 81 65536) (.box (-37) 83 65536)) (.split (.box (-39) 85 65536) (.box (-39) 87 65536) (.box (-37) 85 65536) (.box (-37) 87 65536)) (.box (-17) 41 32768) (.box (-17) 43 32768)),by decide +kernel⟩

private theorem part0n315 : Verified (leaf row0 332300 520600 937940) (-19) 45 32768 :=
  ⟨(.split (.box (-39) 89 65536) (.box (-39) 91 65536) (.box (-37) 89 65536) (.split (.box (-75) 181 131072) (.box (-75) 183 131072) (.box (-73) 181 131072) (.box (-73) 183 131072))),by decide +kernel⟩

private theorem part0n316 : Verified (leaf row0 332300 520600 937940) (-19) 47 32768 :=
  ⟨(.split (.split (.box (-79) 185 131072) (.box (-79) 187 131072) (.box (-77) 185 131072) (.box (-77) 187 131072)) (.box (-39) 95 65536) (.box (-37) 93 65536) (.split (.box (-75) 189 131072) (.box (-75) 191 131072) (.box (-73) 189 131072) (.box (-73) 191 131072))),by decide +kernel⟩

private theorem part0n317 : Verified (leaf row0 332300 520600 937940) (-17) 45 32768 :=
  ⟨(.split (.box (-35) 89 65536) (.box (-35) 91 65536) (.box (-33) 89 65536) (.box (-33) 91 65536)),by decide +kernel⟩

private theorem part0n318 : Verified (leaf row0 332300 520600 937940) (-17) 47 32768 :=
  ⟨(.split (.split (.box (-71) 185 131072) (.box (-71) 187 131072) (.box (-69) 185 131072) (.box (-69) 187 131072)) (.split (.box (-71) 189 131072) (.box (-71) 191 131072) (.box (-69) 189 131072) (.box (-69) 191 131072)) (.box (-33) 93 65536) (.box (-33) 95 65536)),by decide +kernel⟩

private theorem part0n314 : Verified (leaf row0 332300 520600 937940) (-9) 23 16384 :=
  branch (-9) 23 16384 part0n315 part0n316 part0n317 part0n318

private theorem part0n310 : Verified (leaf row0 332300 520600 937940) (-5) 11 8192 :=
  branch (-5) 11 8192 part0n311 part0n312 part0n313 part0n314

private theorem part0n302 : Verified (leaf row0 332300 520600 937940) (-3) 5 4096 :=
  branch (-3) 5 4096 part0n303 part0n304 part0n305 part0n310

private theorem part0n320 : Verified (leaf row0 332300 520600 937940) (-7) 13 8192 :=
  ⟨(.split (.box (-15) 25 16384) (.box (-15) 27 16384) (.box (-13) 25 16384) (.box (-13) 27 16384)),by decide +kernel⟩

private theorem part0n321 : Verified (leaf row0 332300 520600 937940) (-7) 15 8192 :=
  ⟨(.box (-7) 15 8192),by decide +kernel⟩

private theorem part0n323 : Verified (leaf row0 332300 520600 937940) (-11) 25 16384 :=
  ⟨(.split (.box (-23) 49 32768) (.box (-23) 51 32768) (.box (-21) 49 32768) (.box (-21) 51 32768)),by decide +kernel⟩

private theorem part0n324 : Verified (leaf row0 332300 520600 937940) (-11) 27 16384 :=
  ⟨(.split (.box (-23) 53 32768) (.box (-23) 55 32768) (.box (-21) 53 32768) (.box (-21) 55 32768)),by decide +kernel⟩

private theorem part0n326 : Verified (leaf row0 332300 520600 937940) (-19) 49 32768 :=
  ⟨(.split (.box (-39) 97 65536) (.box (-39) 99 65536) (.split (.box (-75) 193 131072) (.box (-75) 195 131072) (.box (-73) 193 131072) (.box (-73) 195 131072)) (.split (.box (-75) 197 131072) (.box (-75) 199 131072) (.box (-73) 197 131072) (.box (-73) 199 131072))),by decide +kernel⟩

private theorem part0n327 : Verified (leaf row0 332300 520600 937940) (-19) 51 32768 :=
  ⟨(.split (.box (-39) 101 65536) (.box (-39) 103 65536) (.box (-37) 101 65536) (.box (-37) 103 65536)),by decide +kernel⟩

private theorem part0n329 : Verified (leaf row0 332300 520600 937940) (-35) 97 65536 :=
  ⟨(.split (.box (-71) 193 131072) (.box (-71) 195 131072) (.box (-69) 193 131072) (.box (-69) 195 131072)),by decide +kernel⟩

private theorem part0n330 : Verified (leaf row0 332300 520600 937940) (-35) 99 65536 :=
  ⟨(.split (.box (-71) 197 131072) (.box (-71) 199 131072) (.box (-69) 197 131072) (.box (-69) 199 131072)),by decide +kernel⟩

private theorem part0n331 : Verified (leaf row0 332300 520600 937940) (-33) 97 65536 :=
  ⟨(.split (.box (-67) 193 131072) (.box (-67) 195 131072) (.box (-65) 193 131072) (.box (-65) 195 131072)),by decide +kernel⟩

private theorem part0n332 : Verified (leaf row0 332300 520600 937940) (-33) 99 65536 :=
  ⟨(.split (.box (-67) 197 131072) (.box (-67) 199 131072) (.box (-65) 197 131072) (.box (-65) 199 131072)),by decide +kernel⟩

private theorem part0n328 : Verified (leaf row0 332300 520600 937940) (-17) 49 32768 :=
  branch (-17) 49 32768 part0n329 part0n330 part0n331 part0n332

private theorem part0n334 : Verified (leaf row0 332300 520600 937940) (-35) 101 65536 :=
  ⟨(.split (.box (-71) 201 131072) (.box (-71) 203 131072) (.box (-69) 201 131072) (.box (-69) 203 131072)),by decide +kernel⟩

private theorem part0n335 : Verified (leaf row0 332300 520600 937940) (-35) 103 65536 :=
  ⟨(.split (.box (-71) 205 131072) (.box (-71) 207 131072) (.box (-69) 205 131072) (.box (-69) 207 131072)),by decide +kernel⟩

private theorem part0n336 : Verified (leaf row0 332300 520600 937940) (-33) 101 65536 :=
  ⟨(.split (.box (-67) 201 131072) (.box (-67) 203 131072) (.box (-65) 201 131072) (.box (-65) 203 131072)),by decide +kernel⟩

private theorem part0n337 : Verified (leaf row0 332300 520600 937940) (-33) 103 65536 :=
  ⟨(.split (.box (-67) 205 131072) (.box (-67) 207 131072) (.box (-65) 205 131072) (.box (-65) 207 131072)),by decide +kernel⟩

private theorem part0n333 : Verified (leaf row0 332300 520600 937940) (-17) 51 32768 :=
  branch (-17) 51 32768 part0n334 part0n335 part0n336 part0n337

private theorem part0n325 : Verified (leaf row0 332300 520600 937940) (-9) 25 16384 :=
  branch (-9) 25 16384 part0n326 part0n327 part0n328 part0n333

private theorem part0n339 : Verified (leaf row0 332300 520600 937940) (-19) 53 32768 :=
  ⟨(.split (.box (-39) 105 65536) (.box (-39) 107 65536) (.box (-37) 105 65536) (.box (-37) 107 65536)),by decide +kernel⟩

private theorem part0n340 : Verified (leaf row0 332300 520600 937940) (-19) 55 32768 :=
  ⟨(.box (-19) 55 32768),by decide +kernel⟩

private theorem part0n341 : Verified (leaf row0 332300 520600 937940) (-17) 53 32768 :=
  ⟨(.split (.split (.box (-71) 209 131072) (.box (-71) 211 131072) (.box (-69) 209 131072) (.box (-69) 211 131072)) (.box (-35) 107 65536) (.split (.box (-67) 209 131072) (.box (-67) 211 131072) (.box (-65) 209 131072) (.box (-65) 211 131072)) (.split (.box (-67) 213 131072) (.box (-67) 215 131072) (.box (-65) 213 131072) (.box (-65) 215 131072))),by decide +kernel⟩

private theorem part0n342 : Verified (leaf row0 332300 520600 937940) (-17) 55 32768 :=
  ⟨(.split (.box (-35) 109 65536) (.box (-35) 111 65536) (.split (.box (-67) 217 131072) (.box (-67) 219 131072) (.box (-65) 217 131072) (.box (-65) 219 131072)) (.box (-33) 111 65536)),by decide +kernel⟩

private theorem part0n338 : Verified (leaf row0 332300 520600 937940) (-9) 27 16384 :=
  branch (-9) 27 16384 part0n339 part0n340 part0n341 part0n342

private theorem part0n322 : Verified (leaf row0 332300 520600 937940) (-5) 13 8192 :=
  branch (-5) 13 8192 part0n323 part0n324 part0n325 part0n338

private theorem part0n343 : Verified (leaf row0 332300 520600 937940) (-5) 15 8192 :=
  ⟨(.split (.box (-11) 29 16384) (.box (-11) 31 16384) (.split (.box (-19) 57 32768) (.box (-19) 59 32768) (.split (.box (-35) 113 65536) (.box (-35) 115 65536) (.box (-33) 113 65536) (.box (-33) 115 65536)) (.box (-17) 59 32768)) (.split (.box (-19) 61 32768) (.box (-19) 63 32768) (.box (-17) 61 32768) (.box (-17) 63 32768))),by decide +kernel⟩

private theorem part0n319 : Verified (leaf row0 332300 520600 937940) (-3) 7 4096 :=
  branch (-3) 7 4096 part0n320 part0n321 part0n322 part0n343

private theorem part0n345 : Verified (leaf row0 332300 520600 937940) (-3) 9 8192 :=
  ⟨(.split (.box (-7) 17 16384) (.box (-7) 19 16384) (.box (-5) 17 16384) (.box (-5) 19 16384)),by decide +kernel⟩

private theorem part0n346 : Verified (leaf row0 332300 520600 937940) (-3) 11 8192 :=
  ⟨(.split (.split (.box (-15) 41 32768) (.box (-15) 43 32768) (.box (-13) 41 32768) (.box (-13) 43 32768)) (.split (.box (-15) 45 32768) (.box (-15) 47 32768) (.box (-13) 45 32768) (.box (-13) 47 32768)) (.box (-5) 21 16384) (.box (-5) 23 16384)),by decide +kernel⟩

private theorem part0n347 : Verified (leaf row0 332300 520600 937940) (-1) 9 8192 :=
  ⟨(.box (-1) 9 8192),by decide +kernel⟩

private theorem part0n348 : Verified (leaf row0 332300 520600 937940) (-1) 11 8192 :=
  ⟨(.box (-1) 11 8192),by decide +kernel⟩

private theorem part0n344 : Verified (leaf row0 332300 520600 937940) (-1) 5 4096 :=
  branch (-1) 5 4096 part0n345 part0n346 part0n347 part0n348

private theorem part0n352 : Verified (leaf row0 332300 520600 937940) (-15) 49 32768 :=
  ⟨(.split (.box (-31) 97 65536) (.box (-31) 99 65536) (.box (-29) 97 65536) (.box (-29) 99 65536)),by decide +kernel⟩

private theorem part0n353 : Verified (leaf row0 332300 520600 937940) (-15) 51 32768 :=
  ⟨(.split (.split (.box (-63) 201 131072) (.box (-63) 203 131072) (.box (-61) 201 131072) (.box (-61) 203 131072)) (.split (.box (-63) 205 131072) (.box (-63) 207 131072) (.box (-61) 205 131072) (.box (-61) 207 131072)) (.box (-29) 101 65536) (.box (-29) 103 65536)),by decide +kernel⟩

private theorem part0n354 : Verified (leaf row0 332300 520600 937940) (-13) 49 32768 :=
  ⟨(.box (-13) 49 32768),by decide +kernel⟩

private theorem part0n355 : Verified (leaf row0 332300 520600 937940) (-13) 51 32768 :=
  ⟨(.box (-13) 51 32768),by decide +kernel⟩

private theorem part0n351 : Verified (leaf row0 332300 520600 937940) (-7) 25 16384 :=
  branch (-7) 25 16384 part0n352 part0n353 part0n354 part0n355

private theorem part0n357 : Verified (leaf row0 332300 520600 937940) (-15) 53 32768 :=
  ⟨(.split (.split (.box (-63) 209 131072) (.box (-63) 211 131072) (.box (-61) 209 131072) (.box (-61) 211 131072)) (.split (.box (-63) 213 131072) (.box (-63) 215 131072) (.box (-61) 213 131072) (.box (-61) 215 131072)) (.box (-29) 105 65536) (.split (.box (-59) 213 131072) (.box (-59) 215 131072) (.box (-57) 213 131072) (.box (-57) 215 131072))),by decide +kernel⟩

private theorem part0n359 : Verified (leaf row0 332300 520600 937940) (-31) 109 65536 :=
  ⟨(.split (.box (-63) 217 131072) (.box (-63) 219 131072) (.box (-61) 217 131072) (.box (-61) 219 131072)),by decide +kernel⟩

private theorem part0n360 : Verified (leaf row0 332300 520600 937940) (-31) 111 65536 :=
  ⟨(.split (.box (-63) 221 131072) (.box (-63) 223 131072) (.box (-61) 221 131072) (.box (-61) 223 131072)),by decide +kernel⟩

private theorem part0n361 : Verified (leaf row0 332300 520600 937940) (-29) 109 65536 :=
  ⟨(.split (.box (-59) 217 131072) (.box (-59) 219 131072) (.box (-57) 217 131072) (.box (-57) 219 131072)),by decide +kernel⟩

private theorem part0n362 : Verified (leaf row0 332300 520600 937940) (-29) 111 65536 :=
  ⟨(.split (.box (-59) 221 131072) (.box (-59) 223 131072) (.box (-57) 221 131072) (.box (-57) 223 131072)),by decide +kernel⟩

private theorem part0n358 : Verified (leaf row0 332300 520600 937940) (-15) 55 32768 :=
  branch (-15) 55 32768 part0n359 part0n360 part0n361 part0n362

private theorem part0n363 : Verified (leaf row0 332300 520600 937940) (-13) 53 32768 :=
  ⟨(.split (.box (-27) 105 65536) (.box (-27) 107 65536) (.box (-25) 105 65536) (.box (-25) 107 65536)),by decide +kernel⟩

private theorem part0n364 : Verified (leaf row0 332300 520600 937940) (-13) 55 32768 :=
  ⟨(.split (.box (-27) 109 65536) (.box (-27) 111 65536) (.box (-25) 109 65536) (.box (-25) 111 65536)),by decide +kernel⟩

private theorem part0n356 : Verified (leaf row0 332300 520600 937940) (-7) 27 16384 :=
  branch (-7) 27 16384 part0n357 part0n358 part0n363 part0n364

private theorem part0n365 : Verified (leaf row0 332300 520600 937940) (-5) 25 16384 :=
  ⟨(.box (-5) 25 16384),by decide +kernel⟩

private theorem part0n366 : Verified (leaf row0 332300 520600 937940) (-5) 27 16384 :=
  ⟨(.split (.box (-11) 53 32768) (.box (-11) 55 32768) (.box (-9) 53 32768) (.box (-9) 55 32768)),by decide +kernel⟩

private theorem part0n350 : Verified (leaf row0 332300 520600 937940) (-3) 13 8192 :=
  branch (-3) 13 8192 part0n351 part0n356 part0n365 part0n366

private theorem part0n369 : Verified (leaf row0 332300 520600 937940) (-15) 57 32768 :=
  ⟨(.split (.split (.box (-63) 225 131072) (.box (-63) 227 131072) (.box (-61) 225 131072) (.box (-61) 227 131072)) (.box (-31) 115 65536) (.box (-29) 113 65536) (.box (-29) 115 65536)),by decide +kernel⟩

private theorem part0n370 : Verified (leaf row0 332300 520600 937940) (-15) 59 32768 :=
  ⟨(.split (.box (-31) 117 65536) (.box (-31) 119 65536) (.box (-29) 117 65536) (.box (-29) 119 65536)),by decide +kernel⟩

private theorem part0n371 : Verified (leaf row0 332300 520600 937940) (-13) 57 32768 :=
  ⟨(.split (.box (-27) 113 65536) (.box (-27) 115 65536) (.box (-25) 113 65536) (.box (-25) 115 65536)),by decide +kernel⟩

private theorem part0n372 : Verified (leaf row0 332300 520600 937940) (-13) 59 32768 :=
  ⟨(.split (.box (-27) 117 65536) (.box (-27) 119 65536) (.box (-25) 117 65536) (.box (-25) 119 65536)),by decide +kernel⟩

private theorem part0n368 : Verified (leaf row0 332300 520600 937940) (-7) 29 16384 :=
  branch (-7) 29 16384 part0n369 part0n370 part0n371 part0n372

private theorem part0n373 : Verified (leaf row0 332300 520600 937940) (-7) 31 16384 :=
  ⟨(.split (.split (.box (-31) 121 65536) (.box (-31) 123 65536) (.box (-29) 121 65536) (.box (-29) 123 65536)) (.box (-15) 63 32768) (.split (.box (-27) 121 65536) (.box (-27) 123 65536) (.box (-25) 121 65536) (.box (-25) 123 65536)) (.split (.box (-27) 125 65536) (.box (-27) 127 65536) (.box (-25) 125 65536) (.box (-25) 127 65536))),by decide +kernel⟩

private theorem part0n374 : Verified (leaf row0 332300 520600 937940) (-5) 29 16384 :=
  ⟨(.split (.box (-11) 57 32768) (.split (.box (-23) 117 65536) (.box (-23) 119 65536) (.box (-21) 117 65536) (.box (-21) 119 65536)) (.box (-9) 57 32768) (.box (-9) 59 32768)),by decide +kernel⟩

private theorem part0n375 : Verified (leaf row0 332300 520600 937940) (-5) 31 16384 :=
  ⟨(.split (.split (.box (-23) 121 65536) (.box (-23) 123 65536) (.box (-21) 121 65536) (.box (-21) 123 65536)) (.box (-11) 63 32768) (.box (-9) 61 32768) (.box (-9) 63 32768)),by decide +kernel⟩

private theorem part0n367 : Verified (leaf row0 332300 520600 937940) (-3) 15 8192 :=
  branch (-3) 15 8192 part0n368 part0n373 part0n374 part0n375

private theorem part0n376 : Verified (leaf row0 332300 520600 937940) (-1) 13 8192 :=
  ⟨(.split (.box (-3) 25 16384) (.box (-3) 27 16384) (.box (-1) 25 16384) (.box (-1) 27 16384)),by decide +kernel⟩

private theorem part0n377 : Verified (leaf row0 332300 520600 937940) (-1) 15 8192 :=
  ⟨(.split (.box (-3) 29 16384) (.box (-3) 31 16384) (.box (-1) 29 16384) (.box (-1) 31 16384)),by decide +kernel⟩

private theorem part0n349 : Verified (leaf row0 332300 520600 937940) (-1) 7 4096 :=
  branch (-1) 7 4096 part0n350 part0n367 part0n376 part0n377

private theorem part0n301 : Verified (leaf row0 332300 520600 937940) (-1) 3 2048 :=
  branch (-1) 3 2048 part0n302 part0n319 part0n344 part0n349

private theorem part0n265 : Verified (leaf row0 332300 520600 937940) (-1) 1 1024 :=
  branch (-1) 1 1024 part0n266 part0n287 part0n288 part0n301

private theorem part0n379 : Verified (leaf row0 332300 520600 937940) (-3) 5 2048 :=
  ⟨(.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)),by decide +kernel⟩

private theorem part0n380 : Verified (leaf row0 332300 520600 937940) (-3) 7 2048 :=
  ⟨(.box (-3) 7 2048),by decide +kernel⟩

private theorem part0n382 : Verified (leaf row0 332300 520600 937940) (-3) 9 4096 :=
  ⟨(.split (.box (-7) 17 8192) (.box (-7) 19 8192) (.split (.box (-11) 33 16384) (.box (-11) 35 16384) (.box (-9) 33 16384) (.box (-9) 35 16384)) (.box (-5) 19 8192)),by decide +kernel⟩

private theorem part0n383 : Verified (leaf row0 332300 520600 937940) (-3) 11 4096 :=
  ⟨(.split (.box (-7) 21 8192) (.box (-7) 23 8192) (.box (-5) 21 8192) (.box (-5) 23 8192)),by decide +kernel⟩

private theorem part0n386 : Verified (leaf row0 332300 520600 937940) (-7) 33 16384 :=
  ⟨(.split (.box (-15) 65 32768) (.box (-15) 67 32768) (.box (-13) 65 32768) (.box (-13) 67 32768)),by decide +kernel⟩

private theorem part0n387 : Verified (leaf row0 332300 520600 937940) (-7) 35 16384 :=
  ⟨(.split (.box (-15) 69 32768) (.box (-15) 71 32768) (.box (-13) 69 32768) (.box (-13) 71 32768)),by decide +kernel⟩

private theorem part0n388 : Verified (leaf row0 332300 520600 937940) (-5) 33 16384 :=
  ⟨(.split (.box (-11) 65 32768) (.box (-11) 67 32768) (.box (-9) 65 32768) (.box (-9) 67 32768)),by decide +kernel⟩

private theorem part0n389 : Verified (leaf row0 332300 520600 937940) (-5) 35 16384 :=
  ⟨(.split (.box (-11) 69 32768) (.box (-11) 71 32768) (.box (-9) 69 32768) (.box (-9) 71 32768)),by decide +kernel⟩

private theorem part0n385 : Verified (leaf row0 332300 520600 937940) (-3) 17 8192 :=
  branch (-3) 17 8192 part0n386 part0n387 part0n388 part0n389

private theorem part0n390 : Verified (leaf row0 332300 520600 937940) (-3) 19 8192 :=
  ⟨(.split (.box (-7) 37 16384) (.box (-7) 39 16384) (.split (.box (-11) 73 32768) (.box (-11) 75 32768) (.box (-9) 73 32768) (.box (-9) 75 32768)) (.box (-5) 39 16384)),by decide +kernel⟩

private theorem part0n391 : Verified (leaf row0 332300 520600 937940) (-1) 17 8192 :=
  ⟨(.split (.split (.box (-7) 65 32768) (.box (-7) 67 32768) (.box (-5) 65 32768) (.box (-5) 67 32768)) (.split (.box (-7) 69 32768) (.box (-7) 71 32768) (.box (-5) 69 32768) (.box (-5) 71 32768)) (.box (-1) 33 16384) (.box (-1) 35 16384)),by decide +kernel⟩

private theorem part0n392 : Verified (leaf row0 332300 520600 937940) (-1) 19 8192 :=
  ⟨(.split (.box (-3) 37 16384) (.box (-3) 39 16384) (.box (-1) 37 16384) (.box (-1) 39 16384)),by decide +kernel⟩

private theorem part0n384 : Verified (leaf row0 332300 520600 937940) (-1) 9 4096 :=
  branch (-1) 9 4096 part0n385 part0n390 part0n391 part0n392

private theorem part0n393 : Verified (leaf row0 332300 520600 937940) (-1) 11 4096 :=
  ⟨(.split (.split (.box (-7) 41 16384) (.box (-7) 43 16384) (.box (-5) 41 16384) (.box (-5) 43 16384)) (.box (-3) 23 8192) (.split (.box (-3) 41 16384) (.box (-3) 43 16384) (.box (-1) 41 16384) (.box (-1) 43 16384)) (.box (-1) 23 8192)),by decide +kernel⟩

private theorem part0n381 : Verified (leaf row0 332300 520600 937940) (-1) 5 2048 :=
  branch (-1) 5 2048 part0n382 part0n383 part0n384 part0n393

private theorem part0n394 : Verified (leaf row0 332300 520600 937940) (-1) 7 2048 :=
  ⟨(.split (.box (-3) 13 4096) (.box (-3) 15 4096) (.split (.box (-3) 25 8192) (.box (-3) 27 8192) (.box (-1) 25 8192) (.box (-1) 27 8192)) (.split (.box (-3) 29 8192) (.box (-3) 31 8192) (.box (-1) 29 8192) (.box (-1) 31 8192))),by decide +kernel⟩

private theorem part0n378 : Verified (leaf row0 332300 520600 937940) (-1) 3 1024 :=
  branch (-1) 3 1024 part0n379 part0n380 part0n381 part0n394

private theorem part0n262 : Verified (leaf row0 332300 520600 937940) (-1) 1 512 :=
  branch (-1) 1 512 part0n263 part0n264 part0n265 part0n378

private theorem part0n396 : Verified (leaf row0 332300 520600 937940) (-3) 5 1024 :=
  ⟨(.box (-3) 5 1024),by decide +kernel⟩

private theorem part0n397 : Verified (leaf row0 332300 520600 937940) (-3) 7 1024 :=
  ⟨(.box (-3) 7 1024),by decide +kernel⟩

private theorem part0n398 : Verified (leaf row0 332300 520600 937940) (-1) 5 1024 :=
  ⟨(.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.box (-1) 17 4096) (.box (-1) 19 4096)) (.split (.box (-3) 21 4096) (.box (-3) 23 4096) (.box (-1) 21 4096) (.box (-1) 23 4096))),by decide +kernel⟩

private theorem part0n399 : Verified (leaf row0 332300 520600 937940) (-1) 7 1024 :=
  ⟨(.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048)),by decide +kernel⟩

private theorem part0n395 : Verified (leaf row0 332300 520600 937940) (-1) 3 512 :=
  branch (-1) 3 512 part0n396 part0n397 part0n398 part0n399

private theorem part0n259 : Verified (leaf row0 332300 520600 937940) (-1) 1 256 :=
  branch (-1) 1 256 part0n260 part0n261 part0n262 part0n395

private theorem part0n400 : Verified (leaf row0 332300 520600 937940) (-1) 3 256 :=
  ⟨(.split (.box (-3) 5 512) (.box (-3) 7 512) (.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.box (-1) 11 1024)) (.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.box (-1) 13 1024) (.box (-1) 15 1024))),by decide +kernel⟩

private theorem part0n256 : Verified (leaf row0 332300 520600 937940) (-1) 1 128 :=
  branch (-1) 1 128 part0n257 part0n258 part0n259 part0n400

private theorem part0n402 : Verified (leaf row0 332300 520600 937940) (-3) 5 256 :=
  ⟨(.box (-3) 5 256),by decide +kernel⟩

private theorem part0n403 : Verified (leaf row0 332300 520600 937940) (-3) 7 256 :=
  ⟨(.box (-3) 7 256),by decide +kernel⟩

private theorem part0n404 : Verified (leaf row0 332300 520600 937940) (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.box (-1) 21 1024) (.box (-1) 23 1024))),by decide +kernel⟩

private theorem part0n405 : Verified (leaf row0 332300 520600 937940) (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem part0n401 : Verified (leaf row0 332300 520600 937940) (-1) 3 128 :=
  branch (-1) 3 128 part0n402 part0n403 part0n404 part0n405

private theorem part0n181 : Verified (leaf row0 332300 520600 937940) (-1) 1 64 :=
  branch (-1) 1 64 part0n182 part0n255 part0n256 part0n401

private theorem part0n407 : Verified (leaf row0 332300 520600 937940) (-3) 5 128 :=
  ⟨(.split (.box (-7) 9 256) (.box (-7) 11 256) (.box (-5) 9 256) (.box (-5) 11 256)),by decide +kernel⟩

private theorem part0n408 : Verified (leaf row0 332300 520600 937940) (-3) 7 128 :=
  ⟨(.split (.box (-7) 13 256) (.box (-7) 15 256) (.box (-5) 13 256) (.box (-5) 15 256)),by decide +kernel⟩

private theorem part0n410 : Verified (leaf row0 332300 520600 937940) (-3) 9 256 :=
  ⟨(.box (-3) 9 256),by decide +kernel⟩

private theorem part0n411 : Verified (leaf row0 332300 520600 937940) (-3) 11 256 :=
  ⟨(.box (-3) 11 256),by decide +kernel⟩

private theorem part0n412 : Verified (leaf row0 332300 520600 937940) (-1) 9 256 :=
  ⟨(.split (.box (-3) 17 512) (.box (-3) 19 512) (.split (.box (-3) 33 1024) (.box (-3) 35 1024) (.box (-1) 33 1024) (.box (-1) 35 1024)) (.split (.box (-3) 37 1024) (.box (-3) 39 1024) (.box (-1) 37 1024) (.box (-1) 39 1024))),by decide +kernel⟩

private theorem part0n413 : Verified (leaf row0 332300 520600 937940) (-1) 11 256 :=
  ⟨(.split (.box (-3) 21 512) (.box (-3) 23 512) (.split (.box (-3) 41 1024) (.box (-3) 43 1024) (.box (-1) 41 1024) (.box (-1) 43 1024)) (.split (.box (-3) 45 1024) (.box (-3) 47 1024) (.box (-1) 45 1024) (.box (-1) 47 1024))),by decide +kernel⟩

private theorem part0n409 : Verified (leaf row0 332300 520600 937940) (-1) 5 128 :=
  branch (-1) 5 128 part0n410 part0n411 part0n412 part0n413

private theorem part0n415 : Verified (leaf row0 332300 520600 937940) (-3) 13 256 :=
  ⟨(.box (-3) 13 256),by decide +kernel⟩

private theorem part0n416 : Verified (leaf row0 332300 520600 937940) (-3) 15 256 :=
  ⟨(.split (.box (-7) 29 512) (.box (-7) 31 512) (.box (-5) 29 512) (.box (-5) 31 512)),by decide +kernel⟩

private theorem part0n417 : Verified (leaf row0 332300 520600 937940) (-1) 13 256 :=
  ⟨(.split (.box (-3) 25 512) (.split (.box (-7) 53 1024) (.box (-7) 55 1024) (.box (-5) 53 1024) (.box (-5) 55 1024)) (.box (-1) 25 512) (.box (-1) 27 512)),by decide +kernel⟩

private theorem part0n418 : Verified (leaf row0 332300 520600 937940) (-1) 15 256 :=
  ⟨(.split (.split (.box (-7) 57 1024) (.box (-7) 59 1024) (.box (-5) 57 1024) (.box (-5) 59 1024)) (.split (.box (-7) 61 1024) (.box (-7) 63 1024) (.box (-5) 61 1024) (.box (-5) 63 1024)) (.box (-1) 29 512) (.box (-1) 31 512)),by decide +kernel⟩

private theorem part0n414 : Verified (leaf row0 332300 520600 937940) (-1) 7 128 :=
  branch (-1) 7 128 part0n415 part0n416 part0n417 part0n418

private theorem part0n406 : Verified (leaf row0 332300 520600 937940) (-1) 3 64 :=
  branch (-1) 3 64 part0n407 part0n408 part0n409 part0n414

private theorem part0n166 : Verified (leaf row0 332300 520600 937940) (-1) 1 32 :=
  branch (-1) 1 32 part0n167 part0n176 part0n181 part0n406

private theorem part0n420 : Verified (leaf row0 332300 520600 937940) (-3) 5 64 :=
  ⟨(.split (.box (-7) 9 128) (.box (-7) 11 128) (.split (.box (-11) 17 256) (.box (-11) 19 256) (.box (-9) 17 256) (.box (-9) 19 256)) (.box (-5) 11 128)),by decide +kernel⟩

private theorem part0n421 : Verified (leaf row0 332300 520600 937940) (-3) 7 64 :=
  ⟨(.split (.box (-7) 13 128) (.box (-7) 15 128) (.box (-5) 13 128) (.box (-5) 15 128)),by decide +kernel⟩

private theorem part0n423 : Verified (leaf row0 332300 520600 937940) (-3) 9 128 :=
  ⟨(.split (.box (-7) 17 256) (.box (-7) 19 256) (.box (-5) 17 256) (.box (-5) 19 256)),by decide +kernel⟩

private theorem part0n424 : Verified (leaf row0 332300 520600 937940) (-3) 11 128 :=
  ⟨(.split (.box (-7) 21 256) (.box (-7) 23 256) (.box (-5) 21 256) (.box (-5) 23 256)),by decide +kernel⟩

private theorem part0n426 : Verified (leaf row0 332300 520600 937940) (-3) 17 256 :=
  ⟨(.split (.box (-7) 33 512) (.box (-7) 35 512) (.box (-5) 33 512) (.split (.box (-11) 69 1024) (.box (-11) 71 1024) (.box (-9) 69 1024) (.box (-9) 71 1024))),by decide +kernel⟩

private theorem part0n427 : Verified (leaf row0 332300 520600 937940) (-3) 19 256 :=
  ⟨(.split (.box (-7) 37 512) (.box (-7) 39 512) (.split (.box (-11) 73 1024) (.box (-11) 75 1024) (.box (-9) 73 1024) (.box (-9) 75 1024)) (.split (.box (-11) 77 1024) (.box (-11) 79 1024) (.box (-9) 77 1024) (.box (-9) 79 1024))),by decide +kernel⟩

private theorem part0n428 : Verified (leaf row0 332300 520600 937940) (-1) 17 256 :=
  ⟨(.split (.split (.box (-7) 65 1024) (.box (-7) 67 1024) (.box (-5) 65 1024) (.box (-5) 67 1024)) (.split (.box (-7) 69 1024) (.box (-7) 71 1024) (.box (-5) 69 1024) (.box (-5) 71 1024)) (.box (-1) 33 512) (.box (-1) 35 512)),by decide +kernel⟩

private theorem part0n429 : Verified (leaf row0 332300 520600 937940) (-1) 19 256 :=
  ⟨(.split (.split (.box (-7) 73 1024) (.box (-7) 75 1024) (.box (-5) 73 1024) (.box (-5) 75 1024)) (.box (-3) 39 512) (.box (-1) 37 512) (.box (-1) 39 512)),by decide +kernel⟩

private theorem part0n425 : Verified (leaf row0 332300 520600 937940) (-1) 9 128 :=
  branch (-1) 9 128 part0n426 part0n427 part0n428 part0n429

private theorem part0n431 : Verified (leaf row0 332300 520600 937940) (-3) 21 256 :=
  ⟨(.split (.box (-7) 41 512) (.split (.box (-15) 85 1024) (.box (-15) 87 1024) (.box (-13) 85 1024) (.box (-13) 87 1024)) (.split (.box (-11) 81 1024) (.box (-11) 83 1024) (.box (-9) 81 1024) (.box (-9) 83 1024)) (.split (.box (-11) 85 1024) (.box (-11) 87 1024) (.box (-9) 85 1024) (.box (-9) 87 1024))),by decide +kernel⟩

private theorem part0n433 : Verified (leaf row0 332300 520600 937940) (-7) 45 512 :=
  ⟨(.split (.box (-15) 89 1024) (.box (-15) 91 1024) (.box (-13) 89 1024) (.box (-13) 91 1024)),by decide +kernel⟩

private theorem part0n434 : Verified (leaf row0 332300 520600 937940) (-7) 47 512 :=
  ⟨(.split (.box (-15) 93 1024) (.box (-15) 95 1024) (.box (-13) 93 1024) (.box (-13) 95 1024)),by decide +kernel⟩

private theorem part0n435 : Verified (leaf row0 332300 520600 937940) (-5) 45 512 :=
  ⟨(.split (.box (-11) 89 1024) (.box (-11) 91 1024) (.box (-9) 89 1024) (.box (-9) 91 1024)),by decide +kernel⟩

private theorem part0n436 : Verified (leaf row0 332300 520600 937940) (-5) 47 512 :=
  ⟨(.split (.box (-11) 93 1024) (.box (-11) 95 1024) (.box (-9) 93 1024) (.box (-9) 95 1024)),by decide +kernel⟩

private theorem part0n432 : Verified (leaf row0 332300 520600 937940) (-3) 23 256 :=
  branch (-3) 23 256 part0n433 part0n434 part0n435 part0n436

private theorem part0n437 : Verified (leaf row0 332300 520600 937940) (-1) 21 256 :=
  ⟨(.split (.box (-3) 41 512) (.box (-3) 43 512) (.box (-1) 41 512) (.box (-1) 43 512)),by decide +kernel⟩

private theorem part0n438 : Verified (leaf row0 332300 520600 937940) (-1) 23 256 :=
  ⟨(.box (-1) 23 256),by decide +kernel⟩

private theorem part0n430 : Verified (leaf row0 332300 520600 937940) (-1) 11 128 :=
  branch (-1) 11 128 part0n431 part0n432 part0n437 part0n438

private theorem part0n422 : Verified (leaf row0 332300 520600 937940) (-1) 5 64 :=
  branch (-1) 5 64 part0n423 part0n424 part0n425 part0n430

private theorem part0n441 : Verified (leaf row0 332300 520600 937940) (-7) 25 256 :=
  ⟨(.box (-7) 25 256),by decide +kernel⟩

private theorem part0n442 : Verified (leaf row0 332300 520600 937940) (-7) 27 256 :=
  ⟨(.box (-7) 27 256),by decide +kernel⟩

private theorem part0n443 : Verified (leaf row0 332300 520600 937940) (-5) 25 256 :=
  ⟨(.split (.box (-11) 49 512) (.box (-11) 51 512) (.box (-9) 49 512) (.split (.box (-19) 101 1024) (.box (-19) 103 1024) (.box (-17) 101 1024) (.box (-17) 103 1024))),by decide +kernel⟩

private theorem part0n444 : Verified (leaf row0 332300 520600 937940) (-5) 27 256 :=
  ⟨(.split (.box (-11) 53 512) (.box (-11) 55 512) (.split (.box (-19) 105 1024) (.box (-19) 107 1024) (.box (-17) 105 1024) (.box (-17) 107 1024)) (.split (.box (-19) 109 1024) (.box (-19) 111 1024) (.box (-17) 109 1024) (.box (-17) 111 1024))),by decide +kernel⟩

private theorem part0n440 : Verified (leaf row0 332300 520600 937940) (-3) 13 128 :=
  branch (-3) 13 128 part0n441 part0n442 part0n443 part0n444

private theorem part0n446 : Verified (leaf row0 332300 520600 937940) (-7) 29 256 :=
  ⟨(.box (-7) 29 256),by decide +kernel⟩

private theorem part0n447 : Verified (leaf row0 332300 520600 937940) (-7) 31 256 :=
  ⟨(.box (-7) 31 256),by decide +kernel⟩

private theorem part0n449 : Verified (leaf row0 332300 520600 937940) (-11) 57 512 :=
  ⟨(.split (.box (-23) 113 1024) (.box (-23) 115 1024) (.box (-21) 113 1024) (.box (-21) 115 1024)),by decide +kernel⟩

private theorem part0n450 : Verified (leaf row0 332300 520600 937940) (-11) 59 512 :=
  ⟨(.split (.box (-23) 117 1024) (.box (-23) 119 1024) (.box (-21) 117 1024) (.box (-21) 119 1024)),by decide +kernel⟩

private theorem part0n451 : Verified (leaf row0 332300 520600 937940) (-9) 57 512 :=
  ⟨(.split (.box (-19) 113 1024) (.box (-19) 115 1024) (.box (-17) 113 1024) (.box (-17) 115 1024)),by decide +kernel⟩

private theorem part0n452 : Verified (leaf row0 332300 520600 937940) (-9) 59 512 :=
  ⟨(.split (.box (-19) 117 1024) (.box (-19) 119 1024) (.box (-17) 117 1024) (.box (-17) 119 1024)),by decide +kernel⟩

private theorem part0n448 : Verified (leaf row0 332300 520600 937940) (-5) 29 256 :=
  branch (-5) 29 256 part0n449 part0n450 part0n451 part0n452

private theorem part0n454 : Verified (leaf row0 332300 520600 937940) (-11) 61 512 :=
  ⟨(.split (.box (-23) 121 1024) (.box (-23) 123 1024) (.box (-21) 121 1024) (.box (-21) 123 1024)),by decide +kernel⟩

private theorem part0n455 : Verified (leaf row0 332300 520600 937940) (-11) 63 512 :=
  ⟨(.split (.box (-23) 125 1024) (.box (-23) 127 1024) (.box (-21) 125 1024) (.box (-21) 127 1024)),by decide +kernel⟩

private theorem part0n456 : Verified (leaf row0 332300 520600 937940) (-9) 61 512 :=
  ⟨(.split (.box (-19) 121 1024) (.box (-19) 123 1024) (.box (-17) 121 1024) (.box (-17) 123 1024)),by decide +kernel⟩

private theorem part0n457 : Verified (leaf row0 332300 520600 937940) (-9) 63 512 :=
  ⟨(.split (.box (-19) 125 1024) (.box (-19) 127 1024) (.box (-17) 125 1024) (.box (-17) 127 1024)),by decide +kernel⟩

private theorem part0n453 : Verified (leaf row0 332300 520600 937940) (-5) 31 256 :=
  branch (-5) 31 256 part0n454 part0n455 part0n456 part0n457

private theorem part0n445 : Verified (leaf row0 332300 520600 937940) (-3) 15 128 :=
  branch (-3) 15 128 part0n446 part0n447 part0n448 part0n453

private theorem part0n459 : Verified (leaf row0 332300 520600 937940) (-3) 25 256 :=
  ⟨(.split (.split (.box (-15) 97 1024) (.box (-15) 99 1024) (.box (-13) 97 1024) (.box (-13) 99 1024)) (.split (.box (-15) 101 1024) (.box (-15) 103 1024) (.box (-13) 101 1024) (.box (-13) 103 1024)) (.box (-5) 49 512) (.box (-5) 51 512)),by decide +kernel⟩

private theorem part0n460 : Verified (leaf row0 332300 520600 937940) (-3) 27 256 :=
  ⟨(.split (.split (.box (-15) 105 1024) (.box (-15) 107 1024) (.box (-13) 105 1024) (.box (-13) 107 1024)) (.split (.box (-15) 109 1024) (.box (-15) 111 1024) (.box (-13) 109 1024) (.box (-13) 111 1024)) (.box (-5) 53 512) (.box (-5) 55 512)),by decide +kernel⟩

private theorem part0n461 : Verified (leaf row0 332300 520600 937940) (-1) 25 256 :=
  ⟨(.box (-1) 25 256),by decide +kernel⟩

private theorem part0n462 : Verified (leaf row0 332300 520600 937940) (-1) 27 256 :=
  ⟨(.box (-1) 27 256),by decide +kernel⟩

private theorem part0n458 : Verified (leaf row0 332300 520600 937940) (-1) 13 128 :=
  branch (-1) 13 128 part0n459 part0n460 part0n461 part0n462

private theorem part0n463 : Verified (leaf row0 332300 520600 937940) (-1) 15 128 :=
  ⟨(.split (.split (.box (-7) 57 512) (.box (-7) 59 512) (.box (-5) 57 512) (.box (-5) 59 512)) (.box (-3) 31 256) (.box (-1) 29 256) (.box (-1) 31 256)),by decide +kernel⟩

private theorem part0n439 : Verified (leaf row0 332300 520600 937940) (-1) 7 64 :=
  branch (-1) 7 64 part0n440 part0n445 part0n458 part0n463

private theorem part0n419 : Verified (leaf row0 332300 520600 937940) (-1) 3 32 :=
  branch (-1) 3 32 part0n420 part0n421 part0n422 part0n439

private theorem part0n155 : Verified (leaf row0 332300 520600 937940) (-1) 1 16 :=
  branch (-1) 1 16 part0n156 part0n161 part0n166 part0n419

private theorem part0n465 : Verified (leaf row0 332300 520600 937940) (-3) 5 32 :=
  ⟨(.split (.split (.box (-15) 17 128) (.box (-15) 19 128) (.box (-13) 17 128) (.box (-13) 19 128)) (.box (-7) 11 64) (.split (.box (-11) 17 128) (.box (-11) 19 128) (.box (-9) 17 128) (.box (-9) 19 128)) (.split (.box (-11) 21 128) (.box (-11) 23 128) (.box (-9) 21 128) (.box (-9) 23 128))),by decide +kernel⟩

private theorem part0n466 : Verified (leaf row0 332300 520600 937940) (-3) 7 32 :=
  ⟨(.split (.box (-7) 13 64) (.box (-7) 15 64) (.split (.box (-11) 25 128) (.box (-11) 27 128) (.box (-9) 25 128) (.box (-9) 27 128)) (.split (.box (-11) 29 128) (.box (-11) 31 128) (.box (-9) 29 128) (.box (-9) 31 128))),by decide +kernel⟩

private theorem part0n468 : Verified (leaf row0 332300 520600 937940) (-3) 9 64 :=
  ⟨(.split (.box (-7) 17 128) (.box (-7) 19 128) (.box (-5) 17 128) (.split (.box (-11) 37 256) (.box (-11) 39 256) (.box (-9) 37 256) (.split (.box (-19) 77 512) (.box (-19) 79 512) (.box (-17) 77 512) (.split (.box (-35) 157 1024) (.box (-35) 159 1024) (.box (-33) 157 1024) (.box (-33) 159 1024))))),by decide +kernel⟩

private theorem part0n470 : Verified (leaf row0 332300 520600 937940) (-7) 21 128 :=
  ⟨(.box (-7) 21 128),by decide +kernel⟩

private theorem part0n471 : Verified (leaf row0 332300 520600 937940) (-7) 23 128 :=
  ⟨(.box (-7) 23 128),by decide +kernel⟩

private theorem part0n473 : Verified (leaf row0 332300 520600 937940) (-11) 41 256 :=
  ⟨(.box (-11) 41 256),by decide +kernel⟩

private theorem part0n474 : Verified (leaf row0 332300 520600 937940) (-11) 43 256 :=
  ⟨(.box (-11) 43 256),by decide +kernel⟩

private theorem part0n475 : Verified (leaf row0 332300 520600 937940) (-9) 41 256 :=
  ⟨(.split (.box (-19) 81 512) (.box (-19) 83 512) (.split (.box (-35) 161 1024) (.box (-35) 163 1024) (.box (-33) 161 1024) (.box (-33) 163 1024)) (.split (.box (-35) 165 1024) (.box (-35) 167 1024) (.box (-33) 165 1024) (.box (-33) 167 1024))),by decide +kernel⟩

private theorem part0n477 : Verified (leaf row0 332300 520600 937940) (-19) 85 512 :=
  ⟨(.box (-19) 85 512),by decide +kernel⟩

private theorem part0n478 : Verified (leaf row0 332300 520600 937940) (-19) 87 512 :=
  ⟨(.split (.box (-39) 173 1024) (.box (-39) 175 1024) (.box (-37) 173 1024) (.box (-37) 175 1024)),by decide +kernel⟩

private theorem part0n479 : Verified (leaf row0 332300 520600 937940) (-17) 85 512 :=
  ⟨(.split (.box (-35) 169 1024) (.box (-35) 171 1024) (.box (-33) 169 1024) (.box (-33) 171 1024)),by decide +kernel⟩

private theorem part0n480 : Verified (leaf row0 332300 520600 937940) (-17) 87 512 :=
  ⟨(.split (.box (-35) 173 1024) (.box (-35) 175 1024) (.box (-33) 173 1024) (.split (.box (-67) 349 2048) (.box (-67) 351 2048) (.box (-65) 349 2048) (.box (-65) 351 2048))),by decide +kernel⟩

private theorem part0n476 : Verified (leaf row0 332300 520600 937940) (-9) 43 256 :=
  branch (-9) 43 256 part0n477 part0n478 part0n479 part0n480

private theorem part0n472 : Verified (leaf row0 332300 520600 937940) (-5) 21 128 :=
  branch (-5) 21 128 part0n473 part0n474 part0n475 part0n476

private theorem part0n482 : Verified (leaf row0 332300 520600 937940) (-11) 45 256 :=
  ⟨(.box (-11) 45 256),by decide +kernel⟩

private theorem part0n483 : Verified (leaf row0 332300 520600 937940) (-11) 47 256 :=
  ⟨(.split (.box (-23) 93 512) (.box (-23) 95 512) (.box (-21) 93 512) (.split (.box (-43) 189 1024) (.box (-43) 191 1024) (.box (-41) 189 1024) (.box (-41) 191 1024))),by decide +kernel⟩

private theorem part0n485 : Verified (leaf row0 332300 520600 937940) (-19) 89 512 :=
  ⟨(.split (.box (-39) 177 1024) (.box (-39) 179 1024) (.box (-37) 177 1024) (.box (-37) 179 1024)),by decide +kernel⟩

private theorem part0n486 : Verified (leaf row0 332300 520600 937940) (-19) 91 512 :=
  ⟨(.split (.box (-39) 181 1024) (.box (-39) 183 1024) (.box (-37) 181 1024) (.box (-37) 183 1024)),by decide +kernel⟩

private theorem part0n487 : Verified (leaf row0 332300 520600 937940) (-17) 89 512 :=
  ⟨(.split (.box (-35) 177 1024) (.box (-35) 179 1024) (.box (-33) 177 1024) (.box (-33) 179 1024)),by decide +kernel⟩

private theorem part0n488 : Verified (leaf row0 332300 520600 937940) (-17) 91 512 :=
  ⟨(.split (.split (.box (-71) 361 2048) (.box (-71) 363 2048) (.box (-69) 361 2048) (.box (-69) 363 2048)) (.split (.box (-71) 365 2048) (.box (-71) 367 2048) (.box (-69) 365 2048) (.box (-69) 367 2048)) (.box (-33) 181 1024) (.box (-33) 183 1024)),by decide +kernel⟩

private theorem part0n484 : Verified (leaf row0 332300 520600 937940) (-9) 45 256 :=
  branch (-9) 45 256 part0n485 part0n486 part0n487 part0n488

private theorem part0n490 : Verified (leaf row0 332300 520600 937940) (-19) 93 512 :=
  ⟨(.split (.box (-39) 185 1024) (.box (-39) 187 1024) (.box (-37) 185 1024) (.split (.box (-75) 373 2048) (.box (-75) 375 2048) (.box (-73) 373 2048) (.box (-73) 375 2048))),by decide +kernel⟩

private theorem part0n491 : Verified (leaf row0 332300 520600 937940) (-19) 95 512 :=
  ⟨(.split (.box (-39) 189 1024) (.box (-39) 191 1024) (.split (.box (-75) 377 2048) (.box (-75) 379 2048) (.box (-73) 377 2048) (.box (-73) 379 2048)) (.split (.box (-75) 381 2048) (.box (-75) 383 2048) (.box (-73) 381 2048) (.box (-73) 383 2048))),by decide +kernel⟩

private theorem part0n492 : Verified (leaf row0 332300 520600 937940) (-17) 93 512 :=
  ⟨(.split (.box (-35) 185 1024) (.box (-35) 187 1024) (.box (-33) 185 1024) (.box (-33) 187 1024)),by decide +kernel⟩

private theorem part0n493 : Verified (leaf row0 332300 520600 937940) (-17) 95 512 :=
  ⟨(.split (.box (-35) 189 1024) (.box (-35) 191 1024) (.box (-33) 189 1024) (.box (-33) 191 1024)),by decide +kernel⟩

private theorem part0n489 : Verified (leaf row0 332300 520600 937940) (-9) 47 256 :=
  branch (-9) 47 256 part0n490 part0n491 part0n492 part0n493

private theorem part0n481 : Verified (leaf row0 332300 520600 937940) (-5) 23 128 :=
  branch (-5) 23 128 part0n482 part0n483 part0n484 part0n489

private theorem part0n469 : Verified (leaf row0 332300 520600 937940) (-3) 11 64 :=
  branch (-3) 11 64 part0n470 part0n471 part0n472 part0n481

private theorem part0n496 : Verified (leaf row0 332300 520600 937940) (-7) 33 256 :=
  ⟨(.split (.box (-15) 65 512) (.box (-15) 67 512) (.split (.box (-27) 129 1024) (.box (-27) 131 1024) (.box (-25) 129 1024) (.box (-25) 131 1024)) (.split (.box (-27) 133 1024) (.box (-27) 135 1024) (.box (-25) 133 1024) (.box (-25) 135 1024))),by decide +kernel⟩

private theorem part0n497 : Verified (leaf row0 332300 520600 937940) (-7) 35 256 :=
  ⟨(.split (.box (-15) 69 512) (.box (-15) 71 512) (.split (.box (-27) 137 1024) (.box (-27) 139 1024) (.box (-25) 137 1024) (.box (-25) 139 1024)) (.split (.box (-27) 141 1024) (.box (-27) 143 1024) (.box (-25) 141 1024) (.box (-25) 143 1024))),by decide +kernel⟩

private theorem part0n498 : Verified (leaf row0 332300 520600 937940) (-5) 33 256 :=
  ⟨(.split (.split (.box (-23) 129 1024) (.box (-23) 131 1024) (.box (-21) 129 1024) (.box (-21) 131 1024)) (.split (.box (-23) 133 1024) (.box (-23) 135 1024) (.box (-21) 133 1024) (.box (-21) 135 1024)) (.split (.box (-19) 129 1024) (.box (-19) 131 1024) (.box (-17) 129 1024) (.box (-17) 131 1024)) (.box (-9) 67 512)),by decide +kernel⟩

private theorem part0n499 : Verified (leaf row0 332300 520600 937940) (-5) 35 256 :=
  ⟨(.split (.split (.box (-23) 137 1024) (.box (-23) 139 1024) (.box (-21) 137 1024) (.box (-21) 139 1024)) (.split (.box (-23) 141 1024) (.box (-23) 143 1024) (.box (-21) 141 1024) (.box (-21) 143 1024)) (.box (-9) 69 512) (.box (-9) 71 512)),by decide +kernel⟩

private theorem part0n495 : Verified (leaf row0 332300 520600 937940) (-3) 17 128 :=
  branch (-3) 17 128 part0n496 part0n497 part0n498 part0n499

private theorem part0n502 : Verified (leaf row0 332300 520600 937940) (-15) 73 512 :=
  ⟨(.split (.box (-31) 145 1024) (.box (-31) 147 1024) (.box (-29) 145 1024) (.box (-29) 147 1024)),by decide +kernel⟩

private theorem part0n503 : Verified (leaf row0 332300 520600 937940) (-15) 75 512 :=
  ⟨(.split (.box (-31) 149 1024) (.box (-31) 151 1024) (.box (-29) 149 1024) (.box (-29) 151 1024)),by decide +kernel⟩

private theorem part0n504 : Verified (leaf row0 332300 520600 937940) (-13) 73 512 :=
  ⟨(.split (.box (-27) 145 1024) (.box (-27) 147 1024) (.box (-25) 145 1024) (.box (-25) 147 1024)),by decide +kernel⟩

private theorem part0n505 : Verified (leaf row0 332300 520600 937940) (-13) 75 512 :=
  ⟨(.split (.box (-27) 149 1024) (.box (-27) 151 1024) (.box (-25) 149 1024) (.box (-25) 151 1024)),by decide +kernel⟩

private theorem part0n501 : Verified (leaf row0 332300 520600 937940) (-7) 37 256 :=
  branch (-7) 37 256 part0n502 part0n503 part0n504 part0n505

private theorem part0n507 : Verified (leaf row0 332300 520600 937940) (-15) 77 512 :=
  ⟨(.split (.box (-31) 153 1024) (.box (-31) 155 1024) (.box (-29) 153 1024) (.box (-29) 155 1024)),by decide +kernel⟩

private theorem part0n508 : Verified (leaf row0 332300 520600 937940) (-15) 79 512 :=
  ⟨(.split (.box (-31) 157 1024) (.box (-31) 159 1024) (.box (-29) 157 1024) (.box (-29) 159 1024)),by decide +kernel⟩

private theorem part0n509 : Verified (leaf row0 332300 520600 937940) (-13) 77 512 :=
  ⟨(.split (.box (-27) 153 1024) (.box (-27) 155 1024) (.box (-25) 153 1024) (.box (-25) 155 1024)),by decide +kernel⟩

private theorem part0n510 : Verified (leaf row0 332300 520600 937940) (-13) 79 512 :=
  ⟨(.split (.box (-27) 157 1024) (.box (-27) 159 1024) (.box (-25) 157 1024) (.box (-25) 159 1024)),by decide +kernel⟩

private theorem part0n506 : Verified (leaf row0 332300 520600 937940) (-7) 39 256 :=
  branch (-7) 39 256 part0n507 part0n508 part0n509 part0n510

private theorem part0n511 : Verified (leaf row0 332300 520600 937940) (-5) 37 256 :=
  ⟨(.split (.split (.box (-23) 145 1024) (.box (-23) 147 1024) (.box (-21) 145 1024) (.box (-21) 147 1024)) (.box (-11) 75 512) (.box (-9) 73 512) (.box (-9) 75 512)),by decide +kernel⟩

private theorem part0n512 : Verified (leaf row0 332300 520600 937940) (-5) 39 256 :=
  ⟨(.box (-5) 39 256),by decide +kernel⟩

private theorem part0n500 : Verified (leaf row0 332300 520600 937940) (-3) 19 128 :=
  branch (-3) 19 128 part0n501 part0n506 part0n511 part0n512

private theorem part0n513 : Verified (leaf row0 332300 520600 937940) (-1) 17 128 :=
  ⟨(.box (-1) 17 128),by decide +kernel⟩

private theorem part0n514 : Verified (leaf row0 332300 520600 937940) (-1) 19 128 :=
  ⟨(.box (-1) 19 128),by decide +kernel⟩

private theorem part0n494 : Verified (leaf row0 332300 520600 937940) (-1) 9 64 :=
  branch (-1) 9 64 part0n495 part0n500 part0n513 part0n514

private theorem part0n517 : Verified (leaf row0 332300 520600 937940) (-7) 41 256 :=
  ⟨(.split (.split (.box (-31) 161 1024) (.box (-31) 163 1024) (.box (-29) 161 1024) (.box (-29) 163 1024)) (.split (.box (-31) 165 1024) (.box (-31) 167 1024) (.box (-29) 165 1024) (.box (-29) 167 1024)) (.split (.box (-27) 161 1024) (.box (-27) 163 1024) (.box (-25) 161 1024) (.box (-25) 163 1024)) (.box (-13) 83 512)),by decide +kernel⟩

private theorem part0n518 : Verified (leaf row0 332300 520600 937940) (-7) 43 256 :=
  ⟨(.split (.split (.box (-31) 169 1024) (.box (-31) 171 1024) (.box (-29) 169 1024) (.box (-29) 171 1024)) (.split (.box (-31) 173 1024) (.box (-31) 175 1024) (.box (-29) 173 1024) (.box (-29) 175 1024)) (.box (-13) 85 512) (.box (-13) 87 512)),by decide +kernel⟩

private theorem part0n519 : Verified (leaf row0 332300 520600 937940) (-5) 41 256 :=
  ⟨(.box (-5) 41 256),by decide +kernel⟩

private theorem part0n520 : Verified (leaf row0 332300 520600 937940) (-5) 43 256 :=
  ⟨(.box (-5) 43 256),by decide +kernel⟩

private theorem part0n516 : Verified (leaf row0 332300 520600 937940) (-3) 21 128 :=
  branch (-3) 21 128 part0n517 part0n518 part0n519 part0n520

private theorem part0n521 : Verified (leaf row0 332300 520600 937940) (-3) 23 128 :=
  ⟨(.split (.split (.box (-15) 89 512) (.box (-15) 91 512) (.box (-13) 89 512) (.box (-13) 91 512)) (.box (-7) 47 256) (.box (-5) 45 256) (.box (-5) 47 256)),by decide +kernel⟩

private theorem part0n522 : Verified (leaf row0 332300 520600 937940) (-1) 21 128 :=
  ⟨(.box (-1) 21 128),by decide +kernel⟩

private theorem part0n523 : Verified (leaf row0 332300 520600 937940) (-1) 23 128 :=
  ⟨(.box (-1) 23 128),by decide +kernel⟩

private theorem part0n515 : Verified (leaf row0 332300 520600 937940) (-1) 11 64 :=
  branch (-1) 11 64 part0n516 part0n521 part0n522 part0n523

private theorem part0n467 : Verified (leaf row0 332300 520600 937940) (-1) 5 32 :=
  branch (-1) 5 32 part0n468 part0n469 part0n494 part0n515

private theorem part0n526 : Verified (leaf row0 332300 520600 937940) (-7) 25 128 :=
  ⟨(.box (-7) 25 128),by decide +kernel⟩

private theorem part0n527 : Verified (leaf row0 332300 520600 937940) (-7) 27 128 :=
  ⟨(.split (.box (-15) 53 256) (.box (-15) 55 256) (.box (-13) 53 256) (.split (.box (-27) 109 512) (.box (-27) 111 512) (.split (.box (-51) 217 1024) (.box (-51) 219 1024) (.box (-49) 217 1024) (.box (-49) 219 1024)) (.split (.box (-51) 221 1024) (.box (-51) 223 1024) (.box (-49) 221 1024) (.box (-49) 223 1024)))),by decide +kernel⟩

private theorem part0n529 : Verified (leaf row0 332300 520600 937940) (-11) 49 256 :=
  ⟨(.split (.box (-23) 97 512) (.box (-23) 99 512) (.split (.box (-43) 193 1024) (.box (-43) 195 1024) (.box (-41) 193 1024) (.box (-41) 195 1024)) (.split (.box (-43) 197 1024) (.box (-43) 199 1024) (.box (-41) 197 1024) (.box (-41) 199 1024))),by decide +kernel⟩

private theorem part0n531 : Verified (leaf row0 332300 520600 937940) (-23) 101 512 :=
  ⟨(.split (.box (-47) 201 1024) (.box (-47) 203 1024) (.box (-45) 201 1024) (.box (-45) 203 1024)),by decide +kernel⟩

private theorem part0n532 : Verified (leaf row0 332300 520600 937940) (-23) 103 512 :=
  ⟨(.split (.box (-47) 205 1024) (.box (-47) 207 1024) (.box (-45) 205 1024) (.box (-45) 207 1024)),by decide +kernel⟩

private theorem part0n533 : Verified (leaf row0 332300 520600 937940) (-21) 101 512 :=
  ⟨(.split (.box (-43) 201 1024) (.box (-43) 203 1024) (.split (.box (-83) 401 2048) (.box (-83) 403 2048) (.box (-81) 401 2048) (.box (-81) 403 2048)) (.split (.box (-83) 405 2048) (.box (-83) 407 2048) (.box (-81) 405 2048) (.box (-81) 407 2048))),by decide +kernel⟩

private theorem part0n534 : Verified (leaf row0 332300 520600 937940) (-21) 103 512 :=
  ⟨(.split (.box (-43) 205 1024) (.split (.box (-87) 413 2048) (.box (-87) 415 2048) (.box (-85) 413 2048) (.box (-85) 415 2048)) (.split (.box (-83) 409 2048) (.box (-83) 411 2048) (.box (-81) 409 2048) (.box (-81) 411 2048)) (.split (.box (-83) 413 2048) (.box (-83) 415 2048) (.box (-81) 413 2048) (.box (-81) 415 2048))),by decide +kernel⟩

private theorem part0n530 : Verified (leaf row0 332300 520600 937940) (-11) 51 256 :=
  branch (-11) 51 256 part0n531 part0n532 part0n533 part0n534

private theorem part0n536 : Verified (leaf row0 332300 520600 937940) (-19) 97 512 :=
  ⟨(.split (.box (-39) 193 1024) (.split (.box (-79) 389 2048) (.box (-79) 391 2048) (.box (-77) 389 2048) (.box (-77) 391 2048)) (.box (-37) 193 1024) (.box (-37) 195 1024)),by decide +kernel⟩

private theorem part0n537 : Verified (leaf row0 332300 520600 937940) (-19) 99 512 :=
  ⟨(.split (.split (.box (-79) 393 2048) (.box (-79) 395 2048) (.box (-77) 393 2048) (.box (-77) 395 2048)) (.split (.box (-79) 397 2048) (.box (-79) 399 2048) (.box (-77) 397 2048) (.box (-77) 399 2048)) (.box (-37) 197 1024) (.box (-37) 199 1024)),by decide +kernel⟩

private theorem part0n538 : Verified (leaf row0 332300 520600 937940) (-17) 97 512 :=
  ⟨(.box (-17) 97 512),by decide +kernel⟩

private theorem part0n539 : Verified (leaf row0 332300 520600 937940) (-17) 99 512 :=
  ⟨(.box (-17) 99 512),by decide +kernel⟩

private theorem part0n535 : Verified (leaf row0 332300 520600 937940) (-9) 49 256 :=
  branch (-9) 49 256 part0n536 part0n537 part0n538 part0n539

private theorem part0n540 : Verified (leaf row0 332300 520600 937940) (-9) 51 256 :=
  ⟨(.split (.split (.box (-39) 201 1024) (.box (-39) 203 1024) (.box (-37) 201 1024) (.box (-37) 203 1024)) (.split (.box (-39) 205 1024) (.box (-39) 207 1024) (.box (-37) 205 1024) (.box (-37) 207 1024)) (.box (-17) 101 512) (.box (-17) 103 512)),by decide +kernel⟩

private theorem part0n528 : Verified (leaf row0 332300 520600 937940) (-5) 25 128 :=
  branch (-5) 25 128 part0n529 part0n530 part0n535 part0n540

private theorem part0n543 : Verified (leaf row0 332300 520600 937940) (-23) 105 512 :=
  ⟨(.split (.box (-47) 209 1024) (.box (-47) 211 1024) (.box (-45) 209 1024) (.box (-45) 211 1024)),by decide +kernel⟩

private theorem part0n544 : Verified (leaf row0 332300 520600 937940) (-23) 107 512 :=
  ⟨(.split (.box (-47) 213 1024) (.box (-47) 215 1024) (.box (-45) 213 1024) (.split (.box (-91) 429 2048) (.box (-91) 431 2048) (.box (-89) 429 2048) (.box (-89) 431 2048))),by decide +kernel⟩

private theorem part0n545 : Verified (leaf row0 332300 520600 937940) (-21) 105 512 :=
  ⟨(.split (.split (.box (-87) 417 2048) (.box (-87) 419 2048) (.box (-85) 417 2048) (.box (-85) 419 2048)) (.split (.box (-87) 421 2048) (.box (-87) 423 2048) (.box (-85) 421 2048) (.box (-85) 423 2048)) (.box (-41) 209 1024) (.box (-41) 211 1024)),by decide +kernel⟩

private theorem part0n546 : Verified (leaf row0 332300 520600 937940) (-21) 107 512 :=
  ⟨(.split (.split (.box (-87) 425 2048) (.box (-87) 427 2048) (.box (-85) 425 2048) (.box (-85) 427 2048)) (.split (.box (-87) 429 2048) (.box (-87) 431 2048) (.box (-85) 429 2048) (.box (-85) 431 2048)) (.box (-41) 213 1024) (.box (-41) 215 1024)),by decide +kernel⟩

private theorem part0n542 : Verified (leaf row0 332300 520600 937940) (-11) 53 256 :=
  branch (-11) 53 256 part0n543 part0n544 part0n545 part0n546

private theorem part0n548 : Verified (leaf row0 332300 520600 937940) (-23) 109 512 :=
  ⟨(.split (.box (-47) 217 1024) (.box (-47) 219 1024) (.split (.box (-91) 433 2048) (.box (-91) 435 2048) (.box (-89) 433 2048) (.box (-89) 435 2048)) (.split (.box (-91) 437 2048) (.box (-91) 439 2048) (.box (-89) 437 2048) (.box (-89) 439 2048))),by decide +kernel⟩

private theorem part0n549 : Verified (leaf row0 332300 520600 937940) (-23) 111 512 :=
  ⟨(.split (.box (-47) 221 1024) (.split (.box (-95) 445 2048) (.box (-95) 447 2048) (.box (-93) 445 2048) (.box (-93) 447 2048)) (.split (.box (-91) 441 2048) (.box (-91) 443 2048) (.box (-89) 441 2048) (.box (-89) 443 2048)) (.box (-45) 223 1024)),by decide +kernel⟩

private theorem part0n550 : Verified (leaf row0 332300 520600 937940) (-21) 109 512 :=
  ⟨(.split (.box (-43) 217 1024) (.box (-43) 219 1024) (.box (-41) 217 1024) (.box (-41) 219 1024)),by decide +kernel⟩

private theorem part0n551 : Verified (leaf row0 332300 520600 937940) (-21) 111 512 :=
  ⟨(.box (-21) 111 512),by decide +kernel⟩

private theorem part0n547 : Verified (leaf row0 332300 520600 937940) (-11) 55 256 :=
  branch (-11) 55 256 part0n548 part0n549 part0n550 part0n551

private theorem part0n552 : Verified (leaf row0 332300 520600 937940) (-9) 53 256 :=
  ⟨(.split (.box (-19) 105 512) (.box (-19) 107 512) (.box (-17) 105 512) (.box (-17) 107 512)),by decide +kernel⟩

private theorem part0n553 : Verified (leaf row0 332300 520600 937940) (-9) 55 256 :=
  ⟨(.box (-9) 55 256),by decide +kernel⟩

private theorem part0n541 : Verified (leaf row0 332300 520600 937940) (-5) 27 128 :=
  branch (-5) 27 128 part0n542 part0n547 part0n552 part0n553

private theorem part0n525 : Verified (leaf row0 332300 520600 937940) (-3) 13 64 :=
  branch (-3) 13 64 part0n526 part0n527 part0n528 part0n541

private theorem part0n556 : Verified (leaf row0 332300 520600 937940) (-15) 57 256 :=
  ⟨(.box (-15) 57 256),by decide +kernel⟩

private theorem part0n557 : Verified (leaf row0 332300 520600 937940) (-15) 59 256 :=
  ⟨(.box (-15) 59 256),by decide +kernel⟩

private theorem part0n558 : Verified (leaf row0 332300 520600 937940) (-13) 57 256 :=
  ⟨(.split (.box (-27) 113 512) (.box (-27) 115 512) (.split (.box (-51) 225 1024) (.box (-51) 227 1024) (.box (-49) 225 1024) (.box (-49) 227 1024)) (.split (.box (-51) 229 1024) (.box (-51) 231 1024) (.box (-49) 229 1024) (.box (-49) 231 1024))),by decide +kernel⟩

private theorem part0n559 : Verified (leaf row0 332300 520600 937940) (-13) 59 256 :=
  ⟨(.split (.box (-27) 117 512) (.split (.box (-55) 237 1024) (.box (-55) 239 1024) (.box (-53) 237 1024) (.box (-53) 239 1024)) (.split (.box (-51) 233 1024) (.box (-51) 235 1024) (.box (-49) 233 1024) (.box (-49) 235 1024)) (.split (.box (-51) 237 1024) (.box (-51) 239 1024) (.box (-49) 237 1024) (.box (-49) 239 1024))),by decide +kernel⟩

private theorem part0n555 : Verified (leaf row0 332300 520600 937940) (-7) 29 128 :=
  branch (-7) 29 128 part0n556 part0n557 part0n558 part0n559

private theorem part0n561 : Verified (leaf row0 332300 520600 937940) (-15) 61 256 :=
  ⟨(.box (-15) 61 256),by decide +kernel⟩

private theorem part0n562 : Verified (leaf row0 332300 520600 937940) (-15) 63 256 :=
  ⟨(.box (-15) 63 256),by decide +kernel⟩

private theorem part0n563 : Verified (leaf row0 332300 520600 937940) (-13) 61 256 :=
  ⟨(.split (.split (.box (-55) 241 1024) (.box (-55) 243 1024) (.box (-53) 241 1024) (.box (-53) 243 1024)) (.box (-27) 123 512) (.split (.box (-51) 241 1024) (.box (-51) 243 1024) (.box (-49) 241 1024) (.box (-49) 243 1024)) (.box (-25) 123 512)),by decide +kernel⟩

private theorem part0n564 : Verified (leaf row0 332300 520600 937940) (-13) 63 256 :=
  ⟨(.split (.box (-27) 125 512) (.box (-27) 127 512) (.box (-25) 125 512) (.box (-25) 127 512)),by decide +kernel⟩

private theorem part0n560 : Verified (leaf row0 332300 520600 937940) (-7) 31 128 :=
  branch (-7) 31 128 part0n561 part0n562 part0n563 part0n564

private theorem part0n567 : Verified (leaf row0 332300 520600 937940) (-23) 113 512 :=
  ⟨(.split (.split (.box (-95) 449 2048) (.box (-95) 451 2048) (.box (-93) 449 2048) (.box (-93) 451 2048)) (.split (.box (-95) 453 2048) (.box (-95) 455 2048) (.box (-93) 453 2048) (.box (-93) 455 2048)) (.box (-45) 225 1024) (.box (-45) 227 1024)),by decide +kernel⟩

private theorem part0n568 : Verified (leaf row0 332300 520600 937940) (-23) 115 512 :=
  ⟨(.split (.box (-47) 229 1024) (.box (-47) 231 1024) (.box (-45) 229 1024) (.box (-45) 231 1024)),by decide +kernel⟩

private theorem part0n569 : Verified (leaf row0 332300 520600 937940) (-21) 113 512 :=
  ⟨(.box (-21) 113 512),by decide +kernel⟩

private theorem part0n570 : Verified (leaf row0 332300 520600 937940) (-21) 115 512 :=
  ⟨(.box (-21) 115 512),by decide +kernel⟩

private theorem part0n566 : Verified (leaf row0 332300 520600 937940) (-11) 57 256 :=
  branch (-11) 57 256 part0n567 part0n568 part0n569 part0n570

private theorem part0n571 : Verified (leaf row0 332300 520600 937940) (-11) 59 256 :=
  ⟨(.split (.split (.box (-47) 233 1024) (.box (-47) 235 1024) (.box (-45) 233 1024) (.box (-45) 235 1024)) (.box (-23) 119 512) (.box (-21) 117 512) (.box (-21) 119 512)),by decide +kernel⟩

private theorem part0n572 : Verified (leaf row0 332300 520600 937940) (-9) 57 256 :=
  ⟨(.box (-9) 57 256),by decide +kernel⟩

private theorem part0n573 : Verified (leaf row0 332300 520600 937940) (-9) 59 256 :=
  ⟨(.box (-9) 59 256),by decide +kernel⟩

private theorem part0n565 : Verified (leaf row0 332300 520600 937940) (-5) 29 128 :=
  branch (-5) 29 128 part0n566 part0n571 part0n572 part0n573

private theorem part0n574 : Verified (leaf row0 332300 520600 937940) (-5) 31 128 :=
  ⟨(.split (.box (-11) 61 256) (.box (-11) 63 256) (.box (-9) 61 256) (.box (-9) 63 256)),by decide +kernel⟩

private theorem part0n554 : Verified (leaf row0 332300 520600 937940) (-3) 15 64 :=
  branch (-3) 15 64 part0n555 part0n560 part0n565 part0n574

private theorem part0n575 : Verified (leaf row0 332300 520600 937940) (-1) 13 64 :=
  ⟨(.split (.box (-3) 25 128) (.box (-3) 27 128) (.box (-1) 25 128) (.box (-1) 27 128)),by decide +kernel⟩

private theorem part0n576 : Verified (leaf row0 332300 520600 937940) (-1) 15 64 :=
  ⟨(.box (-1) 15 64),by decide +kernel⟩

private theorem part0n524 : Verified (leaf row0 332300 520600 937940) (-1) 7 32 :=
  branch (-1) 7 32 part0n525 part0n554 part0n575 part0n576

private theorem part0n464 : Verified (leaf row0 332300 520600 937940) (-1) 3 16 :=
  branch (-1) 3 16 part0n465 part0n466 part0n467 part0n524

private theorem part0n140 : Verified (leaf row0 332300 520600 937940) (-1) 1 8 :=
  branch (-1) 1 8 part0n141 part0n154 part0n155 part0n464

private theorem part0n578 : Verified (leaf row0 332300 520600 937940) (-3) 5 16 :=
  ⟨(.box (-3) 5 16),by decide +kernel⟩

private theorem part0n579 : Verified (leaf row0 332300 520600 937940) (-3) 7 16 :=
  ⟨(.box (-3) 7 16),by decide +kernel⟩

private theorem part0n581 : Verified (leaf row0 332300 520600 937940) (-3) 9 32 :=
  ⟨(.box (-3) 9 32),by decide +kernel⟩

private theorem part0n582 : Verified (leaf row0 332300 520600 937940) (-3) 11 32 :=
  ⟨(.box (-3) 11 32),by decide +kernel⟩

private theorem part0n584 : Verified (leaf row0 332300 520600 937940) (-3) 17 64 :=
  ⟨(.split (.split (.box (-15) 65 256) (.box (-15) 67 256) (.split (.box (-27) 129 512) (.box (-27) 131 512) (.box (-25) 129 512) (.box (-25) 131 512)) (.box (-13) 67 256)) (.box (-7) 35 128) (.box (-5) 33 128) (.box (-5) 35 128)),by decide +kernel⟩

private theorem part0n585 : Verified (leaf row0 332300 520600 937940) (-3) 19 64 :=
  ⟨(.split (.box (-7) 37 128) (.box (-7) 39 128) (.box (-5) 37 128) (.box (-5) 39 128)),by decide +kernel⟩

private theorem part0n586 : Verified (leaf row0 332300 520600 937940) (-1) 17 64 :=
  ⟨(.box (-1) 17 64),by decide +kernel⟩

private theorem part0n587 : Verified (leaf row0 332300 520600 937940) (-1) 19 64 :=
  ⟨(.box (-1) 19 64),by decide +kernel⟩

private theorem part0n583 : Verified (leaf row0 332300 520600 937940) (-1) 9 32 :=
  branch (-1) 9 32 part0n584 part0n585 part0n586 part0n587

private theorem part0n588 : Verified (leaf row0 332300 520600 937940) (-1) 11 32 :=
  ⟨(.box (-1) 11 32),by decide +kernel⟩

private theorem part0n580 : Verified (leaf row0 332300 520600 937940) (-1) 5 16 :=
  branch (-1) 5 16 part0n581 part0n582 part0n583 part0n588

private theorem part0n589 : Verified (leaf row0 332300 520600 937940) (-1) 7 16 :=
  ⟨(.box (-1) 7 16),by decide +kernel⟩

private theorem part0n577 : Verified (leaf row0 332300 520600 937940) (-1) 3 8 :=
  branch (-1) 3 8 part0n578 part0n579 part0n580 part0n589

private theorem part0n137 : Verified (leaf row0 332300 520600 937940) (-1) 1 4 :=
  branch (-1) 1 4 part0n138 part0n139 part0n140 part0n577

private theorem part0n590 : Verified (leaf row0 332300 520600 937940) (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem part0n134 : Verified (leaf row0 332300 520600 937940) (-1) 1 2 :=
  branch (-1) 1 2 part0n135 part0n136 part0n137 part0n590

private theorem part0n592 : Verified (leaf row0 332300 520600 937940) 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem part0n594 : Verified (leaf row0 332300 520600 937940) 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem part0n596 : Verified (leaf row0 332300 520600 937940) 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem part0n598 : Verified (leaf row0 332300 520600 937940) 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem part0n600 : Verified (leaf row0 332300 520600 937940) 1 (-3) 64 :=
  ⟨(.box 1 (-3) 64),by decide +kernel⟩

private theorem part0n601 : Verified (leaf row0 332300 520600 937940) 1 (-1) 64 :=
  ⟨(.split (.box 1 (-3) 128) (.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.box 1 (-1) 2048) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)) (.box 3 (-3) 128) (.box 3 (-1) 128)),by decide +kernel⟩

private theorem part0n602 : Verified (leaf row0 332300 520600 937940) 3 (-3) 64 :=
  ⟨(.box 3 (-3) 64),by decide +kernel⟩

private theorem part0n603 : Verified (leaf row0 332300 520600 937940) 3 (-1) 64 :=
  ⟨(.box 3 (-1) 64),by decide +kernel⟩

private theorem part0n599 : Verified (leaf row0 332300 520600 937940) 1 (-1) 32 :=
  branch 1 (-1) 32 part0n600 part0n601 part0n602 part0n603

private theorem part0n604 : Verified (leaf row0 332300 520600 937940) 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem part0n605 : Verified (leaf row0 332300 520600 937940) 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem part0n597 : Verified (leaf row0 332300 520600 937940) 1 (-1) 16 :=
  branch 1 (-1) 16 part0n598 part0n599 part0n604 part0n605

private theorem part0n606 : Verified (leaf row0 332300 520600 937940) 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem part0n607 : Verified (leaf row0 332300 520600 937940) 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem part0n595 : Verified (leaf row0 332300 520600 937940) 1 (-1) 8 :=
  branch 1 (-1) 8 part0n596 part0n597 part0n606 part0n607

private theorem part0n608 : Verified (leaf row0 332300 520600 937940) 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem part0n609 : Verified (leaf row0 332300 520600 937940) 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem part0n593 : Verified (leaf row0 332300 520600 937940) 1 (-1) 4 :=
  branch 1 (-1) 4 part0n594 part0n595 part0n608 part0n609

private theorem part0n610 : Verified (leaf row0 332300 520600 937940) 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem part0n611 : Verified (leaf row0 332300 520600 937940) 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem part0n591 : Verified (leaf row0 332300 520600 937940) 1 (-1) 2 :=
  branch 1 (-1) 2 part0n592 part0n593 part0n610 part0n611

private theorem part0n622 : Verified (leaf row0 332300 520600 937940) 1 1 2048 :=
  ⟨(.split (.box 1 1 4096) (.box 1 3 4096) (.box 3 1 4096) (.box 3 3 4096)),by decide +kernel⟩

private theorem part0n623 : Verified (leaf row0 332300 520600 937940) 1 3 2048 :=
  ⟨(.split (.box 1 5 4096) (.split (.box 1 13 8192) (.box 1 15 8192) (.box 3 13 8192) (.box 3 15 8192)) (.box 3 5 4096) (.box 3 7 4096)),by decide +kernel⟩

private theorem part0n624 : Verified (leaf row0 332300 520600 937940) 3 1 2048 :=
  ⟨(.split (.box 5 1 4096) (.box 5 3 4096) (.box 7 1 4096) (.box 7 3 4096)),by decide +kernel⟩

private theorem part0n626 : Verified (leaf row0 332300 520600 937940) 5 5 4096 :=
  ⟨(.split (.box 9 9 8192) (.box 9 11 8192) (.box 11 9 8192) (.box 11 11 8192)),by decide +kernel⟩

private theorem part0n627 : Verified (leaf row0 332300 520600 937940) 5 7 4096 :=
  ⟨(.split (.box 9 13 8192) (.box 9 15 8192) (.box 11 13 8192) (.box 11 15 8192)),by decide +kernel⟩

private theorem part0n628 : Verified (leaf row0 332300 520600 937940) 7 5 4096 :=
  ⟨(.split (.box 13 9 8192) (.box 13 11 8192) (.box 15 9 8192) (.box 15 11 8192)),by decide +kernel⟩

private theorem part0n630 : Verified (leaf row0 332300 520600 937940) 13 13 8192 :=
  ⟨(.split (.box 25 25 16384) (.box 25 27 16384) (.box 27 25 16384) (.box 27 27 16384)),by decide +kernel⟩

private theorem part0n631 : Verified (leaf row0 332300 520600 937940) 13 15 8192 :=
  ⟨(.split (.box 25 29 16384) (.box 25 31 16384) (.split (.box 53 57 32768) (.box 53 59 32768) (.box 55 57 32768) (.box 55 59 32768)) (.split (.box 53 61 32768) (.box 53 63 32768) (.box 55 61 32768) (.box 55 63 32768))),by decide +kernel⟩

private theorem part0n632 : Verified (leaf row0 332300 520600 937940) 15 13 8192 :=
  ⟨(.split (.box 29 25 16384) (.split (.box 57 53 32768) (.box 57 55 32768) (.box 59 53 32768) (.box 59 55 32768)) (.box 31 25 16384) (.box 31 27 16384)),by decide +kernel⟩

private theorem part0n634 : Verified (leaf row0 332300 520600 937940) 29 29 16384 :=
  ⟨(.split (.box 57 57 32768) (.box 57 59 32768) (.box 59 57 32768) (.split (.box 117 117 65536) (.box 117 119 65536) (.box 119 117 65536) (.box 119 119 65536))),by decide +kernel⟩

private theorem part0n636 : Verified (leaf row0 332300 520600 937940) 57 61 32768 :=
  ⟨(.box 57 61 32768),by decide +kernel⟩

private theorem part0n637 : Verified (leaf row0 332300 520600 937940) 57 63 32768 :=
  ⟨(.box 57 63 32768),by decide +kernel⟩

private theorem part0n638 : Verified (leaf row0 332300 520600 937940) 59 61 32768 :=
  ⟨(.split (.box 117 121 65536) (.box 117 123 65536) (.split (.box 237 241 131072) (.box 237 243 131072) (.box 239 241 131072) (.box 239 243 131072)) (.split (.box 237 245 131072) (.box 237 247 131072) (.box 239 245 131072) (.box 239 247 131072))),by decide +kernel⟩

private theorem part0n639 : Verified (leaf row0 332300 520600 937940) 59 63 32768 :=
  ⟨(.split (.box 117 125 65536) (.box 117 127 65536) (.box 119 125 65536) (.box 119 127 65536)),by decide +kernel⟩

private theorem part0n635 : Verified (leaf row0 332300 520600 937940) 29 31 16384 :=
  branch 29 31 16384 part0n636 part0n637 part0n638 part0n639

private theorem part0n640 : Verified (leaf row0 332300 520600 937940) 31 29 16384 :=
  ⟨(.split (.box 61 57 32768) (.split (.box 121 117 65536) (.split (.box 241 237 131072) (.box 241 239 131072) (.box 243 237 131072) (.box 243 239 131072)) (.box 123 117 65536) (.box 123 119 65536)) (.box 63 57 32768) (.box 63 59 32768)),by decide +kernel⟩

private theorem part0n642 : Verified (leaf row0 332300 520600 937940) 61 61 32768 :=
  ⟨(.split (.split (.box 241 241 131072) (.box 241 243 131072) (.box 243 241 131072) (.box 243 243 131072)) (.split (.box 241 245 131072) (.box 241 247 131072) (.box 243 245 131072) (.box 243 247 131072)) (.split (.box 245 241 131072) (.box 245 243 131072) (.box 247 241 131072) (.box 247 243 131072)) (.split (.box 245 245 131072) (.box 245 247 131072) (.box 247 245 131072) (.box 247 247 131072))),by decide +kernel⟩

private theorem part0n643 : Verified (leaf row0 332300 520600 937940) 61 63 32768 :=
  ⟨(.split (.split (.box 241 249 131072) (.box 241 251 131072) (.box 243 249 131072) (.box 243 251 131072)) (.box 121 127 65536) (.split (.box 245 249 131072) (.box 245 251 131072) (.box 247 249 131072) (.box 247 251 131072)) (.box 123 127 65536)),by decide +kernel⟩

private theorem part0n644 : Verified (leaf row0 332300 520600 937940) 63 61 32768 :=
  ⟨(.split (.box 125 121 65536) (.split (.box 249 245 131072) (.box 249 247 131072) (.box 251 245 131072) (.box 251 247 131072)) (.box 127 121 65536) (.box 127 123 65536)),by decide +kernel⟩

private theorem part0n645 : Verified (leaf row0 332300 520600 937940) 63 63 32768 :=
  ⟨(.split (.box 125 125 65536) (.box 125 127 65536) (.box 127 125 65536) (.box 127 127 65536)),by decide +kernel⟩

private theorem part0n641 : Verified (leaf row0 332300 520600 937940) 31 31 16384 :=
  branch 31 31 16384 part0n642 part0n643 part0n644 part0n645

private theorem part0n633 : Verified (leaf row0 332300 520600 937940) 15 15 8192 :=
  branch 15 15 8192 part0n634 part0n635 part0n640 part0n641

private theorem part0n629 : Verified (leaf row0 332300 520600 937940) 7 7 4096 :=
  branch 7 7 4096 part0n630 part0n631 part0n632 part0n633

private theorem part0n625 : Verified (leaf row0 332300 520600 937940) 3 3 2048 :=
  branch 3 3 2048 part0n626 part0n627 part0n628 part0n629

private theorem part0n621 : Verified (leaf row0 332300 520600 937940) 1 1 1024 :=
  branch 1 1 1024 part0n622 part0n623 part0n624 part0n625

private theorem part0n647 : Verified (leaf row0 332300 520600 937940) 1 5 2048 :=
  ⟨(.split (.split (.box 1 17 8192) (.box 1 19 8192) (.box 3 17 8192) (.box 3 19 8192)) (.split (.box 1 21 8192) (.box 1 23 8192) (.box 3 21 8192) (.box 3 23 8192)) (.box 3 9 4096) (.box 3 11 4096)),by decide +kernel⟩

private theorem part0n648 : Verified (leaf row0 332300 520600 937940) 1 7 2048 :=
  ⟨(.split (.split (.box 1 25 8192) (.box 1 27 8192) (.box 3 25 8192) (.box 3 27 8192)) (.split (.box 1 29 8192) (.box 1 31 8192) (.box 3 29 8192) (.box 3 31 8192)) (.box 3 13 4096) (.box 3 15 4096)),by decide +kernel⟩

private theorem part0n650 : Verified (leaf row0 332300 520600 937940) 5 9 4096 :=
  ⟨(.split (.box 9 17 8192) (.box 9 19 8192) (.box 11 17 8192) (.box 11 19 8192)),by decide +kernel⟩

private theorem part0n651 : Verified (leaf row0 332300 520600 937940) 5 11 4096 :=
  ⟨(.box 5 11 4096),by decide +kernel⟩

private theorem part0n653 : Verified (leaf row0 332300 520600 937940) 13 17 8192 :=
  ⟨(.split (.box 25 33 16384) (.box 25 35 16384) (.box 27 33 16384) (.box 27 35 16384)),by decide +kernel⟩

private theorem part0n654 : Verified (leaf row0 332300 520600 937940) 13 19 8192 :=
  ⟨(.box 13 19 8192),by decide +kernel⟩

private theorem part0n655 : Verified (leaf row0 332300 520600 937940) 15 17 8192 :=
  ⟨(.split (.split (.box 57 65 32768) (.box 57 67 32768) (.box 59 65 32768) (.box 59 67 32768)) (.box 29 35 16384) (.split (.box 61 65 32768) (.box 61 67 32768) (.box 63 65 32768) (.box 63 67 32768)) (.box 31 35 16384)),by decide +kernel⟩

private theorem part0n656 : Verified (leaf row0 332300 520600 937940) 15 19 8192 :=
  ⟨(.split (.box 29 37 16384) (.box 29 39 16384) (.box 31 37 16384) (.box 31 39 16384)),by decide +kernel⟩

private theorem part0n652 : Verified (leaf row0 332300 520600 937940) 7 9 4096 :=
  branch 7 9 4096 part0n653 part0n654 part0n655 part0n656

private theorem part0n657 : Verified (leaf row0 332300 520600 937940) 7 11 4096 :=
  ⟨(.split (.box 13 21 8192) (.box 13 23 8192) (.box 15 21 8192) (.box 15 23 8192)),by decide +kernel⟩

private theorem part0n649 : Verified (leaf row0 332300 520600 937940) 3 5 2048 :=
  branch 3 5 2048 part0n650 part0n651 part0n652 part0n657

private theorem part0n658 : Verified (leaf row0 332300 520600 937940) 3 7 2048 :=
  ⟨(.split (.box 5 13 4096) (.box 5 15 4096) (.box 7 13 4096) (.box 7 15 4096)),by decide +kernel⟩

private theorem part0n646 : Verified (leaf row0 332300 520600 937940) 1 3 1024 :=
  branch 1 3 1024 part0n647 part0n648 part0n649 part0n658

private theorem part0n659 : Verified (leaf row0 332300 520600 937940) 3 1 1024 :=
  ⟨(.split (.box 5 1 2048) (.split (.box 9 5 4096) (.split (.box 17 13 8192) (.split (.box 33 29 16384) (.split (.box 65 61 32768) (.box 65 63 32768) (.box 67 61 32768) (.box 67 63 32768)) (.box 35 29 16384) (.box 35 31 16384)) (.box 19 13 8192) (.box 19 15 8192)) (.box 11 5 4096) (.box 11 7 4096)) (.box 7 1 2048) (.box 7 3 2048)),by decide +kernel⟩

private theorem part0n662 : Verified (leaf row0 332300 520600 937940) 9 9 4096 :=
  ⟨(.split (.split (.split (.box 65 65 32768) (.box 65 67 32768) (.box 67 65 32768) (.box 67 67 32768)) (.box 33 35 16384) (.box 35 33 16384) (.box 35 35 16384)) (.box 17 19 8192) (.box 19 17 8192) (.box 19 19 8192)),by decide +kernel⟩

private theorem part0n663 : Verified (leaf row0 332300 520600 937940) 9 11 4096 :=
  ⟨(.split (.box 17 21 8192) (.box 17 23 8192) (.box 19 21 8192) (.box 19 23 8192)),by decide +kernel⟩

private theorem part0n664 : Verified (leaf row0 332300 520600 937940) 11 9 4096 :=
  ⟨(.split (.box 21 17 8192) (.box 21 19 8192) (.box 23 17 8192) (.box 23 19 8192)),by decide +kernel⟩

private theorem part0n665 : Verified (leaf row0 332300 520600 937940) 11 11 4096 :=
  ⟨(.box 11 11 4096),by decide +kernel⟩

private theorem part0n661 : Verified (leaf row0 332300 520600 937940) 5 5 2048 :=
  branch 5 5 2048 part0n662 part0n663 part0n664 part0n665

private theorem part0n666 : Verified (leaf row0 332300 520600 937940) 5 7 2048 :=
  ⟨(.split (.box 9 13 4096) (.box 9 15 4096) (.box 11 13 4096) (.box 11 15 4096)),by decide +kernel⟩

private theorem part0n667 : Verified (leaf row0 332300 520600 937940) 7 5 2048 :=
  ⟨(.split (.box 13 9 4096) (.box 13 11 4096) (.box 15 9 4096) (.box 15 11 4096)),by decide +kernel⟩

private theorem part0n668 : Verified (leaf row0 332300 520600 937940) 7 7 2048 :=
  ⟨(.split (.box 13 13 4096) (.box 13 15 4096) (.box 15 13 4096) (.box 15 15 4096)),by decide +kernel⟩

private theorem part0n660 : Verified (leaf row0 332300 520600 937940) 3 3 1024 :=
  branch 3 3 1024 part0n661 part0n666 part0n667 part0n668

private theorem part0n620 : Verified (leaf row0 332300 520600 937940) 1 1 512 :=
  branch 1 1 512 part0n621 part0n646 part0n659 part0n660

private theorem part0n670 : Verified (leaf row0 332300 520600 937940) 1 5 1024 :=
  ⟨(.split (.split (.box 1 17 4096) (.box 1 19 4096) (.box 3 17 4096) (.box 3 19 4096)) (.split (.box 1 21 4096) (.box 1 23 4096) (.box 3 21 4096) (.box 3 23 4096)) (.box 3 9 2048) (.box 3 11 2048)),by decide +kernel⟩

private theorem part0n671 : Verified (leaf row0 332300 520600 937940) 1 7 1024 :=
  ⟨(.split (.box 1 13 2048) (.box 1 15 2048) (.box 3 13 2048) (.box 3 15 2048)),by decide +kernel⟩

private theorem part0n672 : Verified (leaf row0 332300 520600 937940) 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem part0n673 : Verified (leaf row0 332300 520600 937940) 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem part0n669 : Verified (leaf row0 332300 520600 937940) 1 3 512 :=
  branch 1 3 512 part0n670 part0n671 part0n672 part0n673

private theorem part0n674 : Verified (leaf row0 332300 520600 937940) 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.split (.box 9 5 2048) (.box 9 7 2048) (.box 11 5 2048) (.box 11 7 2048)) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem part0n675 : Verified (leaf row0 332300 520600 937940) 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.box 5 7 1024) (.box 7 5 1024) (.box 7 7 1024)),by decide +kernel⟩

private theorem part0n619 : Verified (leaf row0 332300 520600 937940) 1 1 256 :=
  branch 1 1 256 part0n620 part0n669 part0n674 part0n675

private theorem part0n678 : Verified (leaf row0 332300 520600 937940) 1 9 1024 :=
  ⟨(.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)),by decide +kernel⟩

private theorem part0n679 : Verified (leaf row0 332300 520600 937940) 1 11 1024 :=
  ⟨(.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)),by decide +kernel⟩

private theorem part0n680 : Verified (leaf row0 332300 520600 937940) 3 9 1024 :=
  ⟨(.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)),by decide +kernel⟩

private theorem part0n681 : Verified (leaf row0 332300 520600 937940) 3 11 1024 :=
  ⟨(.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048)),by decide +kernel⟩

private theorem part0n677 : Verified (leaf row0 332300 520600 937940) 1 5 512 :=
  branch 1 5 512 part0n678 part0n679 part0n680 part0n681

private theorem part0n682 : Verified (leaf row0 332300 520600 937940) 1 7 512 :=
  ⟨(.split (.box 1 13 1024) (.box 1 15 1024) (.box 3 13 1024) (.box 3 15 1024)),by decide +kernel⟩

private theorem part0n683 : Verified (leaf row0 332300 520600 937940) 3 5 512 :=
  ⟨(.split (.box 5 9 1024) (.box 5 11 1024) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem part0n684 : Verified (leaf row0 332300 520600 937940) 3 7 512 :=
  ⟨(.split (.box 5 13 1024) (.box 5 15 1024) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem part0n676 : Verified (leaf row0 332300 520600 937940) 1 3 256 :=
  branch 1 3 256 part0n677 part0n682 part0n683 part0n684

private theorem part0n685 : Verified (leaf row0 332300 520600 937940) 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem part0n686 : Verified (leaf row0 332300 520600 937940) 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.box 5 7 512) (.box 7 5 512) (.box 7 7 512)),by decide +kernel⟩

private theorem part0n618 : Verified (leaf row0 332300 520600 937940) 1 1 128 :=
  branch 1 1 128 part0n619 part0n676 part0n685 part0n686

private theorem part0n688 : Verified (leaf row0 332300 520600 937940) 1 5 256 :=
  ⟨(.split (.split (.box 1 17 1024) (.box 1 19 1024) (.box 3 17 1024) (.box 3 19 1024)) (.split (.box 1 21 1024) (.box 1 23 1024) (.box 3 21 1024) (.box 3 23 1024)) (.box 3 9 512) (.box 3 11 512)),by decide +kernel⟩

private theorem part0n689 : Verified (leaf row0 332300 520600 937940) 1 7 256 :=
  ⟨(.split (.split (.box 1 25 1024) (.box 1 27 1024) (.box 3 25 1024) (.box 3 27 1024)) (.split (.box 1 29 1024) (.box 1 31 1024) (.box 3 29 1024) (.box 3 31 1024)) (.box 3 13 512) (.box 3 15 512)),by decide +kernel⟩

private theorem part0n690 : Verified (leaf row0 332300 520600 937940) 3 5 256 :=
  ⟨(.box 3 5 256),by decide +kernel⟩

private theorem part0n691 : Verified (leaf row0 332300 520600 937940) 3 7 256 :=
  ⟨(.box 3 7 256),by decide +kernel⟩

private theorem part0n687 : Verified (leaf row0 332300 520600 937940) 1 3 128 :=
  branch 1 3 128 part0n688 part0n689 part0n690 part0n691

private theorem part0n692 : Verified (leaf row0 332300 520600 937940) 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.box 5 3 256) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem part0n693 : Verified (leaf row0 332300 520600 937940) 3 3 128 :=
  ⟨(.box 3 3 128),by decide +kernel⟩

private theorem part0n617 : Verified (leaf row0 332300 520600 937940) 1 1 64 :=
  branch 1 1 64 part0n618 part0n687 part0n692 part0n693

private theorem part0n695 : Verified (leaf row0 332300 520600 937940) 1 5 128 :=
  ⟨(.split (.split (.box 1 17 512) (.box 1 19 512) (.box 3 17 512) (.box 3 19 512)) (.split (.box 1 21 512) (.box 1 23 512) (.box 3 21 512) (.box 3 23 512)) (.box 3 9 256) (.box 3 11 256)),by decide +kernel⟩

private theorem part0n696 : Verified (leaf row0 332300 520600 937940) 1 7 128 :=
  ⟨(.split (.box 1 13 256) (.box 1 15 256) (.box 3 13 256) (.box 3 15 256)),by decide +kernel⟩

private theorem part0n697 : Verified (leaf row0 332300 520600 937940) 3 5 128 :=
  ⟨(.box 3 5 128),by decide +kernel⟩

private theorem part0n698 : Verified (leaf row0 332300 520600 937940) 3 7 128 :=
  ⟨(.box 3 7 128),by decide +kernel⟩

private theorem part0n694 : Verified (leaf row0 332300 520600 937940) 1 3 64 :=
  branch 1 3 64 part0n695 part0n696 part0n697 part0n698

private theorem part0n699 : Verified (leaf row0 332300 520600 937940) 3 1 64 :=
  ⟨(.split (.box 5 1 128) (.box 5 3 128) (.box 7 1 128) (.box 7 3 128)),by decide +kernel⟩

private theorem part0n700 : Verified (leaf row0 332300 520600 937940) 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem part0n616 : Verified (leaf row0 332300 520600 937940) 1 1 32 :=
  branch 1 1 32 part0n617 part0n694 part0n699 part0n700

private theorem part0n701 : Verified (leaf row0 332300 520600 937940) 1 3 32 :=
  ⟨(.split (.split (.box 1 9 128) (.box 1 11 128) (.box 3 9 128) (.box 3 11 128)) (.box 1 7 64) (.box 3 5 64) (.box 3 7 64)),by decide +kernel⟩

private theorem part0n702 : Verified (leaf row0 332300 520600 937940) 3 1 32 :=
  ⟨(.box 3 1 32),by decide +kernel⟩

private theorem part0n703 : Verified (leaf row0 332300 520600 937940) 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem part0n615 : Verified (leaf row0 332300 520600 937940) 1 1 16 :=
  branch 1 1 16 part0n616 part0n701 part0n702 part0n703

private theorem part0n704 : Verified (leaf row0 332300 520600 937940) 1 3 16 :=
  ⟨(.box 1 3 16),by decide +kernel⟩

private theorem part0n705 : Verified (leaf row0 332300 520600 937940) 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem part0n706 : Verified (leaf row0 332300 520600 937940) 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem part0n614 : Verified (leaf row0 332300 520600 937940) 1 1 8 :=
  branch 1 1 8 part0n615 part0n704 part0n705 part0n706

private theorem part0n707 : Verified (leaf row0 332300 520600 937940) 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem part0n708 : Verified (leaf row0 332300 520600 937940) 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem part0n709 : Verified (leaf row0 332300 520600 937940) 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem part0n613 : Verified (leaf row0 332300 520600 937940) 1 1 4 :=
  branch 1 1 4 part0n614 part0n707 part0n708 part0n709

private theorem part0n710 : Verified (leaf row0 332300 520600 937940) 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem part0n711 : Verified (leaf row0 332300 520600 937940) 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem part0n712 : Verified (leaf row0 332300 520600 937940) 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem part0n612 : Verified (leaf row0 332300 520600 937940) 1 1 2 :=
  branch 1 1 2 part0n613 part0n710 part0n711 part0n712

private theorem part0n0 : Verified (leaf row0 332300 520600 937940) 0 0 1 :=
  branch 0 0 1 part0n1 part0n134 part0n591 part0n612

theorem checked0 : Verified (leaf row0 332300 520600 937940) 0 0 1 := part0n0

end Page.Twin
