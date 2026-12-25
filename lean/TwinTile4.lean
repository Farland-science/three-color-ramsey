module

public import TwinCheck

@[expose] public section

open Page.Box
namespace Page.Twin

private theorem part4n2 : Verified (leaf row4 321350 533490 908730) (-3) (-3) 4 :=
  ⟨(.box (-3) (-3) 4),by decide +kernel⟩

private theorem part4n3 : Verified (leaf row4 321350 533490 908730) (-3) (-1) 4 :=
  ⟨(.box (-3) (-1) 4),by decide +kernel⟩

private theorem part4n4 : Verified (leaf row4 321350 533490 908730) (-1) (-3) 4 :=
  ⟨(.box (-1) (-3) 4),by decide +kernel⟩

private theorem part4n6 : Verified (leaf row4 321350 533490 908730) (-3) (-3) 8 :=
  ⟨(.box (-3) (-3) 8),by decide +kernel⟩

private theorem part4n8 : Verified (leaf row4 321350 533490 908730) (-7) (-3) 16 :=
  ⟨(.box (-7) (-3) 16),by decide +kernel⟩

private theorem part4n9 : Verified (leaf row4 321350 533490 908730) (-7) (-1) 16 :=
  ⟨(.box (-7) (-1) 16),by decide +kernel⟩

private theorem part4n10 : Verified (leaf row4 321350 533490 908730) (-5) (-3) 16 :=
  ⟨(.box (-5) (-3) 16),by decide +kernel⟩

private theorem part4n12 : Verified (leaf row4 321350 533490 908730) (-11) (-3) 32 :=
  ⟨(.box (-11) (-3) 32),by decide +kernel⟩

private theorem part4n13 : Verified (leaf row4 321350 533490 908730) (-11) (-1) 32 :=
  ⟨(.split (.box (-23) (-3) 64) (.box (-23) (-1) 64) (.box (-21) (-3) 64) (.box (-21) (-1) 64)),by decide +kernel⟩

private theorem part4n14 : Verified (leaf row4 321350 533490 908730) (-9) (-3) 32 :=
  ⟨(.split (.box (-19) (-7) 64) (.box (-19) (-5) 64) (.box (-17) (-7) 64) (.box (-17) (-5) 64)),by decide +kernel⟩

private theorem part4n16 : Verified (leaf row4 321350 533490 908730) (-19) (-3) 64 :=
  ⟨(.split (.box (-39) (-7) 128) (.box (-39) (-5) 128) (.box (-37) (-7) 128) (.box (-37) (-5) 128)),by decide +kernel⟩

private theorem part4n17 : Verified (leaf row4 321350 533490 908730) (-19) (-1) 64 :=
  ⟨(.split (.box (-39) (-3) 128) (.box (-39) (-1) 128) (.box (-37) (-3) 128) (.box (-37) (-1) 128)),by decide +kernel⟩

private theorem part4n18 : Verified (leaf row4 321350 533490 908730) (-17) (-3) 64 :=
  ⟨(.split (.box (-35) (-7) 128) (.box (-35) (-5) 128) (.box (-33) (-7) 128) (.box (-33) (-5) 128)),by decide +kernel⟩

private theorem part4n19 : Verified (leaf row4 321350 533490 908730) (-17) (-1) 64 :=
  ⟨(.split (.box (-35) (-3) 128) (.box (-35) (-1) 128) (.box (-33) (-3) 128) (.box (-33) (-1) 128)),by decide +kernel⟩

private theorem part4n15 : Verified (leaf row4 321350 533490 908730) (-9) (-1) 32 :=
  branch (-9) (-1) 32 part4n16 part4n17 part4n18 part4n19

private theorem part4n11 : Verified (leaf row4 321350 533490 908730) (-5) (-1) 16 :=
  branch (-5) (-1) 16 part4n12 part4n13 part4n14 part4n15

private theorem part4n7 : Verified (leaf row4 321350 533490 908730) (-3) (-1) 8 :=
  branch (-3) (-1) 8 part4n8 part4n9 part4n10 part4n11

private theorem part4n20 : Verified (leaf row4 321350 533490 908730) (-1) (-3) 8 :=
  ⟨(.split (.box (-3) (-7) 16) (.box (-3) (-5) 16) (.box (-1) (-7) 16) (.box (-1) (-5) 16)),by decide +kernel⟩

private theorem part4n22 : Verified (leaf row4 321350 533490 908730) (-3) (-3) 16 :=
  ⟨(.split (.box (-7) (-7) 32) (.split (.box (-15) (-11) 64) (.box (-15) (-9) 64) (.box (-13) (-11) 64) (.box (-13) (-9) 64)) (.split (.box (-11) (-15) 64) (.box (-11) (-13) 64) (.box (-9) (-15) 64) (.box (-9) (-13) 64)) (.split (.box (-11) (-11) 64) (.box (-11) (-9) 64) (.box (-9) (-11) 64) (.split (.box (-19) (-19) 128) (.box (-19) (-17) 128) (.box (-17) (-19) 128) (.box (-17) (-17) 128)))),by decide +kernel⟩

private theorem part4n24 : Verified (leaf row4 321350 533490 908730) (-7) (-3) 32 :=
  ⟨(.split (.box (-15) (-7) 64) (.split (.box (-31) (-11) 128) (.box (-31) (-9) 128) (.box (-29) (-11) 128) (.box (-29) (-9) 128)) (.split (.box (-27) (-15) 128) (.box (-27) (-13) 128) (.box (-25) (-15) 128) (.box (-25) (-13) 128)) (.split (.box (-27) (-11) 128) (.box (-27) (-9) 128) (.box (-25) (-11) 128) (.box (-25) (-9) 128))),by decide +kernel⟩

private theorem part4n26 : Verified (leaf row4 321350 533490 908730) (-15) (-3) 64 :=
  ⟨(.split (.box (-31) (-7) 128) (.box (-31) (-5) 128) (.box (-29) (-7) 128) (.box (-29) (-5) 128)),by decide +kernel⟩

private theorem part4n27 : Verified (leaf row4 321350 533490 908730) (-15) (-1) 64 :=
  ⟨(.split (.box (-31) (-3) 128) (.box (-31) (-1) 128) (.box (-29) (-3) 128) (.box (-29) (-1) 128)),by decide +kernel⟩

private theorem part4n28 : Verified (leaf row4 321350 533490 908730) (-13) (-3) 64 :=
  ⟨(.split (.box (-27) (-7) 128) (.box (-27) (-5) 128) (.box (-25) (-7) 128) (.box (-25) (-5) 128)),by decide +kernel⟩

private theorem part4n29 : Verified (leaf row4 321350 533490 908730) (-13) (-1) 64 :=
  ⟨(.split (.box (-27) (-3) 128) (.box (-27) (-1) 128) (.box (-25) (-3) 128) (.box (-25) (-1) 128)),by decide +kernel⟩

private theorem part4n25 : Verified (leaf row4 321350 533490 908730) (-7) (-1) 32 :=
  branch (-7) (-1) 32 part4n26 part4n27 part4n28 part4n29

private theorem part4n31 : Verified (leaf row4 321350 533490 908730) (-11) (-7) 64 :=
  ⟨(.split (.box (-23) (-15) 128) (.box (-23) (-13) 128) (.box (-21) (-15) 128) (.box (-21) (-13) 128)),by decide +kernel⟩

private theorem part4n32 : Verified (leaf row4 321350 533490 908730) (-11) (-5) 64 :=
  ⟨(.split (.box (-23) (-11) 128) (.box (-23) (-9) 128) (.box (-21) (-11) 128) (.box (-21) (-9) 128)),by decide +kernel⟩

private theorem part4n33 : Verified (leaf row4 321350 533490 908730) (-9) (-7) 64 :=
  ⟨(.split (.box (-19) (-15) 128) (.box (-19) (-13) 128) (.box (-17) (-15) 128) (.box (-17) (-13) 128)),by decide +kernel⟩

private theorem part4n34 : Verified (leaf row4 321350 533490 908730) (-9) (-5) 64 :=
  ⟨(.split (.box (-19) (-11) 128) (.box (-19) (-9) 128) (.box (-17) (-11) 128) (.box (-17) (-9) 128)),by decide +kernel⟩

private theorem part4n30 : Verified (leaf row4 321350 533490 908730) (-5) (-3) 32 :=
  branch (-5) (-3) 32 part4n31 part4n32 part4n33 part4n34

private theorem part4n36 : Verified (leaf row4 321350 533490 908730) (-11) (-3) 64 :=
  ⟨(.split (.box (-23) (-7) 128) (.box (-23) (-5) 128) (.box (-21) (-7) 128) (.box (-21) (-5) 128)),by decide +kernel⟩

private theorem part4n37 : Verified (leaf row4 321350 533490 908730) (-11) (-1) 64 :=
  ⟨(.split (.split (.box (-47) (-7) 256) (.box (-47) (-5) 256) (.box (-45) (-7) 256) (.box (-45) (-5) 256)) (.box (-23) (-1) 128) (.split (.box (-43) (-7) 256) (.box (-43) (-5) 256) (.box (-41) (-7) 256) (.box (-41) (-5) 256)) (.box (-21) (-1) 128)),by decide +kernel⟩

private theorem part4n38 : Verified (leaf row4 321350 533490 908730) (-9) (-3) 64 :=
  ⟨(.split (.box (-19) (-7) 128) (.split (.box (-39) (-11) 256) (.box (-39) (-9) 256) (.box (-37) (-11) 256) (.box (-37) (-9) 256)) (.box (-17) (-7) 128) (.split (.box (-35) (-11) 256) (.box (-35) (-9) 256) (.box (-33) (-11) 256) (.box (-33) (-9) 256))),by decide +kernel⟩

private theorem part4n40 : Verified (leaf row4 321350 533490 908730) (-19) (-3) 128 :=
  ⟨(.split (.box (-39) (-7) 256) (.box (-39) (-5) 256) (.box (-37) (-7) 256) (.box (-37) (-5) 256)),by decide +kernel⟩

private theorem part4n41 : Verified (leaf row4 321350 533490 908730) (-19) (-1) 128 :=
  ⟨(.split (.box (-39) (-3) 256) (.box (-39) (-1) 256) (.box (-37) (-3) 256) (.box (-37) (-1) 256)),by decide +kernel⟩

private theorem part4n42 : Verified (leaf row4 321350 533490 908730) (-17) (-3) 128 :=
  ⟨(.split (.box (-35) (-7) 256) (.box (-35) (-5) 256) (.box (-33) (-7) 256) (.box (-33) (-5) 256)),by decide +kernel⟩

private theorem part4n43 : Verified (leaf row4 321350 533490 908730) (-17) (-1) 128 :=
  ⟨(.split (.box (-35) (-3) 256) (.box (-35) (-1) 256) (.box (-33) (-3) 256) (.box (-33) (-1) 256)),by decide +kernel⟩

private theorem part4n39 : Verified (leaf row4 321350 533490 908730) (-9) (-1) 64 :=
  branch (-9) (-1) 64 part4n40 part4n41 part4n42 part4n43

private theorem part4n35 : Verified (leaf row4 321350 533490 908730) (-5) (-1) 32 :=
  branch (-5) (-1) 32 part4n36 part4n37 part4n38 part4n39

private theorem part4n23 : Verified (leaf row4 321350 533490 908730) (-3) (-1) 16 :=
  branch (-3) (-1) 16 part4n24 part4n25 part4n30 part4n35

private theorem part4n44 : Verified (leaf row4 321350 533490 908730) (-1) (-3) 16 :=
  ⟨(.split (.box (-3) (-7) 32) (.split (.box (-7) (-11) 64) (.split (.box (-15) (-19) 128) (.box (-15) (-17) 128) (.box (-13) (-19) 128) (.box (-13) (-17) 128)) (.box (-5) (-11) 64) (.box (-5) (-9) 64)) (.box (-1) (-7) 32) (.box (-1) (-5) 32)),by decide +kernel⟩

private theorem part4n47 : Verified (leaf row4 321350 533490 908730) (-7) (-7) 64 :=
  ⟨(.split (.box (-15) (-15) 128) (.box (-15) (-13) 128) (.box (-13) (-15) 128) (.box (-13) (-13) 128)),by decide +kernel⟩

private theorem part4n48 : Verified (leaf row4 321350 533490 908730) (-7) (-5) 64 :=
  ⟨(.split (.box (-15) (-11) 128) (.box (-15) (-9) 128) (.box (-13) (-11) 128) (.box (-13) (-9) 128)),by decide +kernel⟩

private theorem part4n49 : Verified (leaf row4 321350 533490 908730) (-5) (-7) 64 :=
  ⟨(.split (.box (-11) (-15) 128) (.box (-11) (-13) 128) (.box (-9) (-15) 128) (.box (-9) (-13) 128)),by decide +kernel⟩

private theorem part4n50 : Verified (leaf row4 321350 533490 908730) (-5) (-5) 64 :=
  ⟨(.split (.box (-11) (-11) 128) (.box (-11) (-9) 128) (.box (-9) (-11) 128) (.split (.box (-19) (-19) 256) (.box (-19) (-17) 256) (.box (-17) (-19) 256) (.box (-17) (-17) 256))),by decide +kernel⟩

private theorem part4n46 : Verified (leaf row4 321350 533490 908730) (-3) (-3) 32 :=
  branch (-3) (-3) 32 part4n47 part4n48 part4n49 part4n50

private theorem part4n52 : Verified (leaf row4 321350 533490 908730) (-7) (-3) 64 :=
  ⟨(.split (.box (-15) (-7) 128) (.split (.box (-31) (-11) 256) (.box (-31) (-9) 256) (.box (-29) (-11) 256) (.box (-29) (-9) 256)) (.split (.box (-27) (-15) 256) (.box (-27) (-13) 256) (.box (-25) (-15) 256) (.box (-25) (-13) 256)) (.split (.box (-27) (-11) 256) (.box (-27) (-9) 256) (.box (-25) (-11) 256) (.box (-25) (-9) 256))),by decide +kernel⟩

private theorem part4n54 : Verified (leaf row4 321350 533490 908730) (-15) (-3) 128 :=
  ⟨(.split (.box (-31) (-7) 256) (.box (-31) (-5) 256) (.box (-29) (-7) 256) (.box (-29) (-5) 256)),by decide +kernel⟩

private theorem part4n55 : Verified (leaf row4 321350 533490 908730) (-15) (-1) 128 :=
  ⟨(.split (.box (-31) (-3) 256) (.box (-31) (-1) 256) (.box (-29) (-3) 256) (.box (-29) (-1) 256)),by decide +kernel⟩

private theorem part4n56 : Verified (leaf row4 321350 533490 908730) (-13) (-3) 128 :=
  ⟨(.split (.box (-27) (-7) 256) (.box (-27) (-5) 256) (.box (-25) (-7) 256) (.box (-25) (-5) 256)),by decide +kernel⟩

private theorem part4n57 : Verified (leaf row4 321350 533490 908730) (-13) (-1) 128 :=
  ⟨(.split (.box (-27) (-3) 256) (.box (-27) (-1) 256) (.split (.box (-51) (-7) 512) (.box (-51) (-5) 512) (.box (-49) (-7) 512) (.box (-49) (-5) 512)) (.box (-25) (-1) 256)),by decide +kernel⟩

private theorem part4n53 : Verified (leaf row4 321350 533490 908730) (-7) (-1) 64 :=
  branch (-7) (-1) 64 part4n54 part4n55 part4n56 part4n57

private theorem part4n59 : Verified (leaf row4 321350 533490 908730) (-11) (-7) 128 :=
  ⟨(.split (.box (-23) (-15) 256) (.box (-23) (-13) 256) (.box (-21) (-15) 256) (.box (-21) (-13) 256)),by decide +kernel⟩

private theorem part4n60 : Verified (leaf row4 321350 533490 908730) (-11) (-5) 128 :=
  ⟨(.split (.box (-23) (-11) 256) (.box (-23) (-9) 256) (.box (-21) (-11) 256) (.box (-21) (-9) 256)),by decide +kernel⟩

private theorem part4n61 : Verified (leaf row4 321350 533490 908730) (-9) (-7) 128 :=
  ⟨(.split (.box (-19) (-15) 256) (.box (-19) (-13) 256) (.box (-17) (-15) 256) (.box (-17) (-13) 256)),by decide +kernel⟩

private theorem part4n62 : Verified (leaf row4 321350 533490 908730) (-9) (-5) 128 :=
  ⟨(.split (.box (-19) (-11) 256) (.box (-19) (-9) 256) (.box (-17) (-11) 256) (.box (-17) (-9) 256)),by decide +kernel⟩

private theorem part4n58 : Verified (leaf row4 321350 533490 908730) (-5) (-3) 64 :=
  branch (-5) (-3) 64 part4n59 part4n60 part4n61 part4n62

private theorem part4n64 : Verified (leaf row4 321350 533490 908730) (-11) (-3) 128 :=
  ⟨(.split (.box (-23) (-7) 256) (.split (.box (-47) (-11) 512) (.box (-47) (-9) 512) (.box (-45) (-11) 512) (.box (-45) (-9) 512)) (.box (-21) (-7) 256) (.split (.box (-43) (-11) 512) (.box (-43) (-9) 512) (.box (-41) (-11) 512) (.box (-41) (-9) 512))),by decide +kernel⟩

private theorem part4n66 : Verified (leaf row4 321350 533490 908730) (-23) (-3) 256 :=
  ⟨(.split (.box (-47) (-7) 512) (.box (-47) (-5) 512) (.box (-45) (-7) 512) (.box (-45) (-5) 512)),by decide +kernel⟩

private theorem part4n67 : Verified (leaf row4 321350 533490 908730) (-23) (-1) 256 :=
  ⟨(.split (.box (-47) (-3) 512) (.box (-47) (-1) 512) (.box (-45) (-3) 512) (.box (-45) (-1) 512)),by decide +kernel⟩

private theorem part4n68 : Verified (leaf row4 321350 533490 908730) (-21) (-3) 256 :=
  ⟨(.split (.box (-43) (-7) 512) (.box (-43) (-5) 512) (.box (-41) (-7) 512) (.box (-41) (-5) 512)),by decide +kernel⟩

private theorem part4n69 : Verified (leaf row4 321350 533490 908730) (-21) (-1) 256 :=
  ⟨(.split (.box (-43) (-3) 512) (.box (-43) (-1) 512) (.box (-41) (-3) 512) (.box (-41) (-1) 512)),by decide +kernel⟩

private theorem part4n65 : Verified (leaf row4 321350 533490 908730) (-11) (-1) 128 :=
  branch (-11) (-1) 128 part4n66 part4n67 part4n68 part4n69

private theorem part4n70 : Verified (leaf row4 321350 533490 908730) (-9) (-3) 128 :=
  ⟨(.split (.box (-19) (-7) 256) (.split (.box (-39) (-11) 512) (.box (-39) (-9) 512) (.box (-37) (-11) 512) (.box (-37) (-9) 512)) (.box (-17) (-7) 256) (.split (.box (-35) (-11) 512) (.box (-35) (-9) 512) (.box (-33) (-11) 512) (.box (-33) (-9) 512))),by decide +kernel⟩

private theorem part4n72 : Verified (leaf row4 321350 533490 908730) (-19) (-3) 256 :=
  ⟨(.split (.box (-39) (-7) 512) (.box (-39) (-5) 512) (.box (-37) (-7) 512) (.box (-37) (-5) 512)),by decide +kernel⟩

private theorem part4n73 : Verified (leaf row4 321350 533490 908730) (-19) (-1) 256 :=
  ⟨(.split (.box (-39) (-3) 512) (.box (-39) (-1) 512) (.box (-37) (-3) 512) (.box (-37) (-1) 512)),by decide +kernel⟩

private theorem part4n74 : Verified (leaf row4 321350 533490 908730) (-17) (-3) 256 :=
  ⟨(.split (.box (-35) (-7) 512) (.split (.box (-71) (-11) 1024) (.box (-71) (-9) 1024) (.box (-69) (-11) 1024) (.box (-69) (-9) 1024)) (.box (-33) (-7) 512) (.split (.box (-67) (-11) 1024) (.box (-67) (-9) 1024) (.box (-65) (-11) 1024) (.box (-65) (-9) 1024))),by decide +kernel⟩

private theorem part4n75 : Verified (leaf row4 321350 533490 908730) (-17) (-1) 256 :=
  ⟨(.split (.box (-35) (-3) 512) (.box (-35) (-1) 512) (.box (-33) (-3) 512) (.split (.box (-67) (-3) 1024) (.box (-67) (-1) 1024) (.box (-65) (-3) 1024) (.box (-65) (-1) 1024))),by decide +kernel⟩

private theorem part4n71 : Verified (leaf row4 321350 533490 908730) (-9) (-1) 128 :=
  branch (-9) (-1) 128 part4n72 part4n73 part4n74 part4n75

private theorem part4n63 : Verified (leaf row4 321350 533490 908730) (-5) (-1) 64 :=
  branch (-5) (-1) 64 part4n64 part4n65 part4n70 part4n71

private theorem part4n51 : Verified (leaf row4 321350 533490 908730) (-3) (-1) 32 :=
  branch (-3) (-1) 32 part4n52 part4n53 part4n58 part4n63

private theorem part4n76 : Verified (leaf row4 321350 533490 908730) (-1) (-3) 32 :=
  ⟨(.split (.box (-3) (-7) 64) (.split (.box (-7) (-11) 128) (.split (.box (-15) (-19) 256) (.box (-15) (-17) 256) (.box (-13) (-19) 256) (.box (-13) (-17) 256)) (.box (-5) (-11) 128) (.box (-5) (-9) 128)) (.box (-1) (-7) 64) (.box (-1) (-5) 64)),by decide +kernel⟩

private theorem part4n79 : Verified (leaf row4 321350 533490 908730) (-7) (-7) 128 :=
  ⟨(.split (.box (-15) (-15) 256) (.box (-15) (-13) 256) (.box (-13) (-15) 256) (.box (-13) (-13) 256)),by decide +kernel⟩

private theorem part4n80 : Verified (leaf row4 321350 533490 908730) (-7) (-5) 128 :=
  ⟨(.split (.box (-15) (-11) 256) (.box (-15) (-9) 256) (.box (-13) (-11) 256) (.box (-13) (-9) 256)),by decide +kernel⟩

private theorem part4n81 : Verified (leaf row4 321350 533490 908730) (-5) (-7) 128 :=
  ⟨(.split (.box (-11) (-15) 256) (.box (-11) (-13) 256) (.box (-9) (-15) 256) (.box (-9) (-13) 256)),by decide +kernel⟩

private theorem part4n82 : Verified (leaf row4 321350 533490 908730) (-5) (-5) 128 :=
  ⟨(.split (.box (-11) (-11) 256) (.box (-11) (-9) 256) (.box (-9) (-11) 256) (.split (.box (-19) (-19) 512) (.box (-19) (-17) 512) (.box (-17) (-19) 512) (.box (-17) (-17) 512))),by decide +kernel⟩

private theorem part4n78 : Verified (leaf row4 321350 533490 908730) (-3) (-3) 64 :=
  branch (-3) (-3) 64 part4n79 part4n80 part4n81 part4n82

private theorem part4n84 : Verified (leaf row4 321350 533490 908730) (-7) (-3) 128 :=
  ⟨(.split (.box (-15) (-7) 256) (.split (.box (-31) (-11) 512) (.box (-31) (-9) 512) (.box (-29) (-11) 512) (.box (-29) (-9) 512)) (.split (.box (-27) (-15) 512) (.box (-27) (-13) 512) (.box (-25) (-15) 512) (.box (-25) (-13) 512)) (.split (.box (-27) (-11) 512) (.box (-27) (-9) 512) (.box (-25) (-11) 512) (.box (-25) (-9) 512))),by decide +kernel⟩

private theorem part4n86 : Verified (leaf row4 321350 533490 908730) (-15) (-3) 256 :=
  ⟨(.split (.box (-31) (-7) 512) (.split (.box (-63) (-11) 1024) (.box (-63) (-9) 1024) (.box (-61) (-11) 1024) (.box (-61) (-9) 1024)) (.box (-29) (-7) 512) (.split (.box (-59) (-11) 1024) (.box (-59) (-9) 1024) (.box (-57) (-11) 1024) (.box (-57) (-9) 1024))),by decide +kernel⟩

private theorem part4n88 : Verified (leaf row4 321350 533490 908730) (-31) (-3) 512 :=
  ⟨(.split (.box (-63) (-7) 1024) (.box (-63) (-5) 1024) (.box (-61) (-7) 1024) (.box (-61) (-5) 1024)),by decide +kernel⟩

private theorem part4n89 : Verified (leaf row4 321350 533490 908730) (-31) (-1) 512 :=
  ⟨(.split (.box (-63) (-3) 1024) (.box (-63) (-1) 1024) (.box (-61) (-3) 1024) (.box (-61) (-1) 1024)),by decide +kernel⟩

private theorem part4n90 : Verified (leaf row4 321350 533490 908730) (-29) (-3) 512 :=
  ⟨(.split (.box (-59) (-7) 1024) (.box (-59) (-5) 1024) (.split (.box (-115) (-15) 2048) (.box (-115) (-13) 2048) (.box (-113) (-15) 2048) (.box (-113) (-13) 2048)) (.split (.box (-115) (-11) 2048) (.box (-115) (-9) 2048) (.box (-113) (-11) 2048) (.box (-113) (-9) 2048))),by decide +kernel⟩

private theorem part4n91 : Verified (leaf row4 321350 533490 908730) (-29) (-1) 512 :=
  ⟨(.split (.box (-59) (-3) 1024) (.box (-59) (-1) 1024) (.box (-57) (-3) 1024) (.box (-57) (-1) 1024)),by decide +kernel⟩

private theorem part4n87 : Verified (leaf row4 321350 533490 908730) (-15) (-1) 256 :=
  branch (-15) (-1) 256 part4n88 part4n89 part4n90 part4n91

private theorem part4n92 : Verified (leaf row4 321350 533490 908730) (-13) (-3) 256 :=
  ⟨(.split (.box (-27) (-7) 512) (.split (.box (-55) (-11) 1024) (.box (-55) (-9) 1024) (.box (-53) (-11) 1024) (.box (-53) (-9) 1024)) (.box (-25) (-7) 512) (.split (.box (-51) (-11) 1024) (.box (-51) (-9) 1024) (.box (-49) (-11) 1024) (.box (-49) (-9) 1024))),by decide +kernel⟩

private theorem part4n95 : Verified (leaf row4 321350 533490 908730) (-55) (-7) 1024 :=
  ⟨(.split (.box (-111) (-15) 2048) (.box (-111) (-13) 2048) (.box (-109) (-15) 2048) (.box (-109) (-13) 2048)),by decide +kernel⟩

private theorem part4n96 : Verified (leaf row4 321350 533490 908730) (-55) (-5) 1024 :=
  ⟨(.split (.box (-111) (-11) 2048) (.box (-111) (-9) 2048) (.box (-109) (-11) 2048) (.box (-109) (-9) 2048)),by decide +kernel⟩

private theorem part4n97 : Verified (leaf row4 321350 533490 908730) (-53) (-7) 1024 :=
  ⟨(.split (.box (-107) (-15) 2048) (.box (-107) (-13) 2048) (.box (-105) (-15) 2048) (.box (-105) (-13) 2048)),by decide +kernel⟩

private theorem part4n98 : Verified (leaf row4 321350 533490 908730) (-53) (-5) 1024 :=
  ⟨(.split (.box (-107) (-11) 2048) (.box (-107) (-9) 2048) (.box (-105) (-11) 2048) (.box (-105) (-9) 2048)),by decide +kernel⟩

private theorem part4n94 : Verified (leaf row4 321350 533490 908730) (-27) (-3) 512 :=
  branch (-27) (-3) 512 part4n95 part4n96 part4n97 part4n98

private theorem part4n99 : Verified (leaf row4 321350 533490 908730) (-27) (-1) 512 :=
  ⟨(.split (.box (-55) (-3) 1024) (.box (-55) (-1) 1024) (.split (.box (-107) (-7) 2048) (.box (-107) (-5) 2048) (.box (-105) (-7) 2048) (.box (-105) (-5) 2048)) (.box (-53) (-1) 1024)),by decide +kernel⟩

private theorem part4n101 : Verified (leaf row4 321350 533490 908730) (-51) (-7) 1024 :=
  ⟨(.split (.box (-103) (-15) 2048) (.box (-103) (-13) 2048) (.box (-101) (-15) 2048) (.box (-101) (-13) 2048)),by decide +kernel⟩

private theorem part4n103 : Verified (leaf row4 321350 533490 908730) (-103) (-11) 2048 :=
  ⟨(.split (.box (-207) (-23) 4096) (.box (-207) (-21) 4096) (.box (-205) (-23) 4096) (.box (-205) (-21) 4096)),by decide +kernel⟩

private theorem part4n104 : Verified (leaf row4 321350 533490 908730) (-103) (-9) 2048 :=
  ⟨(.split (.box (-207) (-19) 4096) (.box (-207) (-17) 4096) (.box (-205) (-19) 4096) (.box (-205) (-17) 4096)),by decide +kernel⟩

private theorem part4n105 : Verified (leaf row4 321350 533490 908730) (-101) (-11) 2048 :=
  ⟨(.split (.box (-203) (-23) 4096) (.box (-203) (-21) 4096) (.box (-201) (-23) 4096) (.box (-201) (-21) 4096)),by decide +kernel⟩

private theorem part4n106 : Verified (leaf row4 321350 533490 908730) (-101) (-9) 2048 :=
  ⟨(.split (.box (-203) (-19) 4096) (.box (-203) (-17) 4096) (.box (-201) (-19) 4096) (.box (-201) (-17) 4096)),by decide +kernel⟩

private theorem part4n102 : Verified (leaf row4 321350 533490 908730) (-51) (-5) 1024 :=
  branch (-51) (-5) 1024 part4n103 part4n104 part4n105 part4n106

private theorem part4n107 : Verified (leaf row4 321350 533490 908730) (-49) (-7) 1024 :=
  ⟨(.split (.box (-99) (-15) 2048) (.box (-99) (-13) 2048) (.box (-97) (-15) 2048) (.box (-97) (-13) 2048)),by decide +kernel⟩

private theorem part4n109 : Verified (leaf row4 321350 533490 908730) (-99) (-11) 2048 :=
  ⟨(.split (.box (-199) (-23) 4096) (.box (-199) (-21) 4096) (.box (-197) (-23) 4096) (.split (.box (-395) (-43) 8192) (.box (-395) (-41) 8192) (.box (-393) (-43) 8192) (.box (-393) (-41) 8192))),by decide +kernel⟩

private theorem part4n110 : Verified (leaf row4 321350 533490 908730) (-99) (-9) 2048 :=
  ⟨(.split (.split (.box (-399) (-39) 8192) (.box (-399) (-37) 8192) (.box (-397) (-39) 8192) (.box (-397) (-37) 8192)) (.box (-199) (-17) 4096) (.split (.box (-395) (-39) 8192) (.box (-395) (-37) 8192) (.box (-393) (-39) 8192) (.box (-393) (-37) 8192)) (.box (-197) (-17) 4096)),by decide +kernel⟩

private theorem part4n111 : Verified (leaf row4 321350 533490 908730) (-97) (-11) 2048 :=
  ⟨(.split (.box (-195) (-23) 4096) (.split (.box (-391) (-43) 8192) (.box (-391) (-41) 8192) (.box (-389) (-43) 8192) (.box (-389) (-41) 8192)) (.box (-193) (-23) 4096) (.split (.box (-387) (-43) 8192) (.box (-387) (-41) 8192) (.box (-385) (-43) 8192) (.split (.box (-771) (-83) 16384) (.box (-771) (-81) 16384) (.box (-769) (-83) 16384) (.box (-769) (-81) 16384)))),by decide +kernel⟩

private theorem part4n113 : Verified (leaf row4 321350 533490 908730) (-195) (-19) 4096 :=
  ⟨(.split (.box (-391) (-39) 8192) (.box (-391) (-37) 8192) (.box (-389) (-39) 8192) (.box (-389) (-37) 8192)),by decide +kernel⟩

private theorem part4n114 : Verified (leaf row4 321350 533490 908730) (-195) (-17) 4096 :=
  ⟨(.box (-195) (-17) 4096),by decide +kernel⟩

private theorem part4n115 : Verified (leaf row4 321350 533490 908730) (-193) (-19) 4096 :=
  ⟨(.split (.split (.box (-775) (-79) 16384) (.box (-775) (-77) 16384) (.box (-773) (-79) 16384) (.box (-773) (-77) 16384)) (.box (-387) (-37) 8192) (.split (.box (-771) (-79) 16384) (.box (-771) (-77) 16384) (.box (-769) (-79) 16384) (.box (-769) (-77) 16384)) (.box (-385) (-37) 8192)),by decide +kernel⟩

private theorem part4n116 : Verified (leaf row4 321350 533490 908730) (-193) (-17) 4096 :=
  ⟨(.box (-193) (-17) 4096),by decide +kernel⟩

private theorem part4n112 : Verified (leaf row4 321350 533490 908730) (-97) (-9) 2048 :=
  branch (-97) (-9) 2048 part4n113 part4n114 part4n115 part4n116

private theorem part4n108 : Verified (leaf row4 321350 533490 908730) (-49) (-5) 1024 :=
  branch (-49) (-5) 1024 part4n109 part4n110 part4n111 part4n112

private theorem part4n100 : Verified (leaf row4 321350 533490 908730) (-25) (-3) 512 :=
  branch (-25) (-3) 512 part4n101 part4n102 part4n107 part4n108

private theorem part4n117 : Verified (leaf row4 321350 533490 908730) (-25) (-1) 512 :=
  ⟨(.split (.split (.box (-103) (-7) 2048) (.box (-103) (-5) 2048) (.box (-101) (-7) 2048) (.box (-101) (-5) 2048)) (.box (-51) (-1) 1024) (.split (.box (-99) (-7) 2048) (.box (-99) (-5) 2048) (.box (-97) (-7) 2048) (.box (-97) (-5) 2048)) (.box (-49) (-1) 1024)),by decide +kernel⟩

private theorem part4n93 : Verified (leaf row4 321350 533490 908730) (-13) (-1) 256 :=
  branch (-13) (-1) 256 part4n94 part4n99 part4n100 part4n117

private theorem part4n85 : Verified (leaf row4 321350 533490 908730) (-7) (-1) 128 :=
  branch (-7) (-1) 128 part4n86 part4n87 part4n92 part4n93

private theorem part4n119 : Verified (leaf row4 321350 533490 908730) (-11) (-7) 256 :=
  ⟨(.split (.box (-23) (-15) 512) (.box (-23) (-13) 512) (.box (-21) (-15) 512) (.box (-21) (-13) 512)),by decide +kernel⟩

private theorem part4n120 : Verified (leaf row4 321350 533490 908730) (-11) (-5) 256 :=
  ⟨(.split (.box (-23) (-11) 512) (.box (-23) (-9) 512) (.box (-21) (-11) 512) (.box (-21) (-9) 512)),by decide +kernel⟩

private theorem part4n121 : Verified (leaf row4 321350 533490 908730) (-9) (-7) 256 :=
  ⟨(.split (.box (-19) (-15) 512) (.box (-19) (-13) 512) (.box (-17) (-15) 512) (.box (-17) (-13) 512)),by decide +kernel⟩

private theorem part4n122 : Verified (leaf row4 321350 533490 908730) (-9) (-5) 256 :=
  ⟨(.split (.box (-19) (-11) 512) (.box (-19) (-9) 512) (.box (-17) (-11) 512) (.box (-17) (-9) 512)),by decide +kernel⟩

private theorem part4n118 : Verified (leaf row4 321350 533490 908730) (-5) (-3) 128 :=
  branch (-5) (-3) 128 part4n119 part4n120 part4n121 part4n122

private theorem part4n124 : Verified (leaf row4 321350 533490 908730) (-11) (-3) 256 :=
  ⟨(.split (.box (-23) (-7) 512) (.split (.box (-47) (-11) 1024) (.box (-47) (-9) 1024) (.box (-45) (-11) 1024) (.box (-45) (-9) 1024)) (.box (-21) (-7) 512) (.split (.box (-43) (-11) 1024) (.box (-43) (-9) 1024) (.box (-41) (-11) 1024) (.box (-41) (-9) 1024))),by decide +kernel⟩

private theorem part4n127 : Verified (leaf row4 321350 533490 908730) (-47) (-7) 1024 :=
  ⟨(.split (.box (-95) (-15) 2048) (.box (-95) (-13) 2048) (.box (-93) (-15) 2048) (.box (-93) (-13) 2048)),by decide +kernel⟩

private theorem part4n130 : Verified (leaf row4 321350 533490 908730) (-191) (-23) 4096 :=
  ⟨(.box (-191) (-23) 4096),by decide +kernel⟩

private theorem part4n131 : Verified (leaf row4 321350 533490 908730) (-191) (-21) 4096 :=
  ⟨(.split (.box (-383) (-43) 8192) (.split (.box (-767) (-83) 16384) (.box (-767) (-81) 16384) (.box (-765) (-83) 16384) (.box (-765) (-81) 16384)) (.box (-381) (-43) 8192) (.split (.box (-763) (-83) 16384) (.box (-763) (-81) 16384) (.box (-761) (-83) 16384) (.box (-761) (-81) 16384))),by decide +kernel⟩

private theorem part4n132 : Verified (leaf row4 321350 533490 908730) (-189) (-23) 4096 :=
  ⟨(.box (-189) (-23) 4096),by decide +kernel⟩

private theorem part4n133 : Verified (leaf row4 321350 533490 908730) (-189) (-21) 4096 :=
  ⟨(.split (.box (-379) (-43) 8192) (.split (.box (-759) (-83) 16384) (.box (-759) (-81) 16384) (.box (-757) (-83) 16384) (.box (-757) (-81) 16384)) (.box (-377) (-43) 8192) (.split (.box (-755) (-83) 16384) (.box (-755) (-81) 16384) (.box (-753) (-83) 16384) (.box (-753) (-81) 16384))),by decide +kernel⟩

private theorem part4n129 : Verified (leaf row4 321350 533490 908730) (-95) (-11) 2048 :=
  branch (-95) (-11) 2048 part4n130 part4n131 part4n132 part4n133

private theorem part4n136 : Verified (leaf row4 321350 533490 908730) (-383) (-39) 8192 :=
  ⟨(.split (.box (-767) (-79) 16384) (.box (-767) (-77) 16384) (.box (-765) (-79) 16384) (.box (-765) (-77) 16384)),by decide +kernel⟩

private theorem part4n137 : Verified (leaf row4 321350 533490 908730) (-383) (-37) 8192 :=
  ⟨(.split (.box (-767) (-75) 16384) (.box (-767) (-73) 16384) (.box (-765) (-75) 16384) (.box (-765) (-73) 16384)),by decide +kernel⟩

private theorem part4n139 : Verified (leaf row4 321350 533490 908730) (-763) (-79) 16384 :=
  ⟨(.split (.box (-1527) (-159) 32768) (.box (-1527) (-157) 32768) (.box (-1525) (-159) 32768) (.box (-1525) (-157) 32768)),by decide +kernel⟩

private theorem part4n140 : Verified (leaf row4 321350 533490 908730) (-763) (-77) 16384 :=
  ⟨(.split (.box (-1527) (-155) 32768) (.box (-1527) (-153) 32768) (.box (-1525) (-155) 32768) (.box (-1525) (-153) 32768)),by decide +kernel⟩

private theorem part4n141 : Verified (leaf row4 321350 533490 908730) (-761) (-79) 16384 :=
  ⟨(.split (.box (-1523) (-159) 32768) (.box (-1523) (-157) 32768) (.box (-1521) (-159) 32768) (.box (-1521) (-157) 32768)),by decide +kernel⟩

private theorem part4n142 : Verified (leaf row4 321350 533490 908730) (-761) (-77) 16384 :=
  ⟨(.split (.box (-1523) (-155) 32768) (.box (-1523) (-153) 32768) (.box (-1521) (-155) 32768) (.box (-1521) (-153) 32768)),by decide +kernel⟩

private theorem part4n138 : Verified (leaf row4 321350 533490 908730) (-381) (-39) 8192 :=
  branch (-381) (-39) 8192 part4n139 part4n140 part4n141 part4n142

private theorem part4n143 : Verified (leaf row4 321350 533490 908730) (-381) (-37) 8192 :=
  ⟨(.split (.box (-763) (-75) 16384) (.box (-763) (-73) 16384) (.box (-761) (-75) 16384) (.box (-761) (-73) 16384)),by decide +kernel⟩

private theorem part4n135 : Verified (leaf row4 321350 533490 908730) (-191) (-19) 4096 :=
  branch (-191) (-19) 4096 part4n136 part4n137 part4n138 part4n143

private theorem part4n144 : Verified (leaf row4 321350 533490 908730) (-191) (-17) 4096 :=
  ⟨(.split (.box (-383) (-35) 8192) (.box (-383) (-33) 8192) (.box (-381) (-35) 8192) (.box (-381) (-33) 8192)),by decide +kernel⟩

private theorem part4n147 : Verified (leaf row4 321350 533490 908730) (-759) (-79) 16384 :=
  ⟨(.split (.box (-1519) (-159) 32768) (.box (-1519) (-157) 32768) (.box (-1517) (-159) 32768) (.box (-1517) (-157) 32768)),by decide +kernel⟩

private theorem part4n148 : Verified (leaf row4 321350 533490 908730) (-759) (-77) 16384 :=
  ⟨(.split (.box (-1519) (-155) 32768) (.box (-1519) (-153) 32768) (.split (.box (-3035) (-311) 65536) (.box (-3035) (-309) 65536) (.box (-3033) (-311) 65536) (.box (-3033) (-309) 65536)) (.box (-1517) (-153) 32768)),by decide +kernel⟩

private theorem part4n149 : Verified (leaf row4 321350 533490 908730) (-757) (-79) 16384 :=
  ⟨(.split (.box (-1515) (-159) 32768) (.split (.box (-3031) (-315) 65536) (.box (-3031) (-313) 65536) (.box (-3029) (-315) 65536) (.box (-3029) (-313) 65536)) (.box (-1513) (-159) 32768) (.split (.box (-3027) (-315) 65536) (.box (-3027) (-313) 65536) (.box (-3025) (-315) 65536) (.box (-3025) (-313) 65536))),by decide +kernel⟩

private theorem part4n151 : Verified (leaf row4 321350 533490 908730) (-1515) (-155) 32768 :=
  ⟨(.split (.box (-3031) (-311) 65536) (.box (-3031) (-309) 65536) (.box (-3029) (-311) 65536) (.box (-3029) (-309) 65536)),by decide +kernel⟩

private theorem part4n152 : Verified (leaf row4 321350 533490 908730) (-1515) (-153) 32768 :=
  ⟨(.box (-1515) (-153) 32768),by decide +kernel⟩

private theorem part4n153 : Verified (leaf row4 321350 533490 908730) (-1513) (-155) 32768 :=
  ⟨(.split (.box (-3027) (-311) 65536) (.box (-3027) (-309) 65536) (.box (-3025) (-311) 65536) (.split (.box (-6051) (-619) 131072) (.box (-6051) (-617) 131072) (.box (-6049) (-619) 131072) (.box (-6049) (-617) 131072))),by decide +kernel⟩

private theorem part4n154 : Verified (leaf row4 321350 533490 908730) (-1513) (-153) 32768 :=
  ⟨(.split (.box (-3027) (-307) 65536) (.box (-3027) (-305) 65536) (.box (-3025) (-307) 65536) (.box (-3025) (-305) 65536)),by decide +kernel⟩

private theorem part4n150 : Verified (leaf row4 321350 533490 908730) (-757) (-77) 16384 :=
  branch (-757) (-77) 16384 part4n151 part4n152 part4n153 part4n154

private theorem part4n146 : Verified (leaf row4 321350 533490 908730) (-379) (-39) 8192 :=
  branch (-379) (-39) 8192 part4n147 part4n148 part4n149 part4n150

private theorem part4n155 : Verified (leaf row4 321350 533490 908730) (-379) (-37) 8192 :=
  ⟨(.split (.box (-759) (-75) 16384) (.box (-759) (-73) 16384) (.split (.box (-1515) (-151) 32768) (.box (-1515) (-149) 32768) (.box (-1513) (-151) 32768) (.box (-1513) (-149) 32768)) (.box (-757) (-73) 16384)),by decide +kernel⟩

private theorem part4n157 : Verified (leaf row4 321350 533490 908730) (-755) (-79) 16384 :=
  ⟨(.split (.box (-1511) (-159) 32768) (.split (.box (-3023) (-315) 65536) (.box (-3023) (-313) 65536) (.box (-3021) (-315) 65536) (.box (-3021) (-313) 65536)) (.box (-1509) (-159) 32768) (.split (.box (-3019) (-315) 65536) (.box (-3019) (-313) 65536) (.box (-3017) (-315) 65536) (.box (-3017) (-313) 65536))),by decide +kernel⟩

private theorem part4n160 : Verified (leaf row4 321350 533490 908730) (-3023) (-311) 65536 :=
  ⟨(.split (.box (-6047) (-623) 131072) (.box (-6047) (-621) 131072) (.box (-6045) (-623) 131072) (.box (-6045) (-621) 131072)),by decide +kernel⟩

private theorem part4n161 : Verified (leaf row4 321350 533490 908730) (-3023) (-309) 65536 :=
  ⟨(.split (.box (-6047) (-619) 131072) (.box (-6047) (-617) 131072) (.box (-6045) (-619) 131072) (.box (-6045) (-617) 131072)),by decide +kernel⟩

private theorem part4n162 : Verified (leaf row4 321350 533490 908730) (-3021) (-311) 65536 :=
  ⟨(.split (.box (-6043) (-623) 131072) (.box (-6043) (-621) 131072) (.box (-6041) (-623) 131072) (.box (-6041) (-621) 131072)),by decide +kernel⟩

private theorem part4n163 : Verified (leaf row4 321350 533490 908730) (-3021) (-309) 65536 :=
  ⟨(.split (.box (-6043) (-619) 131072) (.box (-6043) (-617) 131072) (.box (-6041) (-619) 131072) (.box (-6041) (-617) 131072)),by decide +kernel⟩

private theorem part4n159 : Verified (leaf row4 321350 533490 908730) (-1511) (-155) 32768 :=
  branch (-1511) (-155) 32768 part4n160 part4n161 part4n162 part4n163

private theorem part4n164 : Verified (leaf row4 321350 533490 908730) (-1511) (-153) 32768 :=
  ⟨(.split (.box (-3023) (-307) 65536) (.box (-3023) (-305) 65536) (.box (-3021) (-307) 65536) (.box (-3021) (-305) 65536)),by decide +kernel⟩

private theorem part4n166 : Verified (leaf row4 321350 533490 908730) (-3019) (-311) 65536 :=
  ⟨(.split (.box (-6039) (-623) 131072) (.box (-6039) (-621) 131072) (.box (-6037) (-623) 131072) (.box (-6037) (-621) 131072)),by decide +kernel⟩

private theorem part4n167 : Verified (leaf row4 321350 533490 908730) (-3019) (-309) 65536 :=
  ⟨(.split (.box (-6039) (-619) 131072) (.box (-6039) (-617) 131072) (.split (.box (-12075) (-1239) 262144) (.box (-12075) (-1237) 262144) (.box (-12073) (-1239) 262144) (.box (-12073) (-1237) 262144)) (.split (.box (-12075) (-1235) 262144) (.box (-12075) (-1233) 262144) (.box (-12073) (-1235) 262144) (.box (-12073) (-1233) 262144))),by decide +kernel⟩

private theorem part4n168 : Verified (leaf row4 321350 533490 908730) (-3017) (-311) 65536 :=
  ⟨(.split (.box (-6035) (-623) 131072) (.box (-6035) (-621) 131072) (.box (-6033) (-623) 131072) (.box (-6033) (-621) 131072)),by decide +kernel⟩

private theorem part4n170 : Verified (leaf row4 321350 533490 908730) (-6035) (-619) 131072 :=
  ⟨(.split (.box (-12071) (-1239) 262144) (.box (-12071) (-1237) 262144) (.box (-12069) (-1239) 262144) (.box (-12069) (-1237) 262144)),by decide +kernel⟩

private theorem part4n171 : Verified (leaf row4 321350 533490 908730) (-6035) (-617) 131072 :=
  ⟨(.split (.box (-12071) (-1235) 262144) (.box (-12071) (-1233) 262144) (.box (-12069) (-1235) 262144) (.box (-12069) (-1233) 262144)),by decide +kernel⟩

private theorem part4n172 : Verified (leaf row4 321350 533490 908730) (-6033) (-619) 131072 :=
  ⟨(.split (.box (-12067) (-1239) 262144) (.box (-12067) (-1237) 262144) (.box (-12065) (-1239) 262144) (.box (-12065) (-1237) 262144)),by decide +kernel⟩

private theorem part4n173 : Verified (leaf row4 321350 533490 908730) (-6033) (-617) 131072 :=
  ⟨(.split (.box (-12067) (-1235) 262144) (.box (-12067) (-1233) 262144) (.box (-12065) (-1235) 262144) (.box (-12065) (-1233) 262144)),by decide +kernel⟩

private theorem part4n169 : Verified (leaf row4 321350 533490 908730) (-3017) (-309) 65536 :=
  branch (-3017) (-309) 65536 part4n170 part4n171 part4n172 part4n173

private theorem part4n165 : Verified (leaf row4 321350 533490 908730) (-1509) (-155) 32768 :=
  branch (-1509) (-155) 32768 part4n166 part4n167 part4n168 part4n169

private theorem part4n174 : Verified (leaf row4 321350 533490 908730) (-1509) (-153) 32768 :=
  ⟨(.split (.split (.box (-6039) (-615) 131072) (.box (-6039) (-613) 131072) (.box (-6037) (-615) 131072) (.box (-6037) (-613) 131072)) (.box (-3019) (-305) 65536) (.split (.box (-6035) (-615) 131072) (.box (-6035) (-613) 131072) (.box (-6033) (-615) 131072) (.box (-6033) (-613) 131072)) (.box (-3017) (-305) 65536)),by decide +kernel⟩

private theorem part4n158 : Verified (leaf row4 321350 533490 908730) (-755) (-77) 16384 :=
  branch (-755) (-77) 16384 part4n159 part4n164 part4n165 part4n174

private theorem part4n175 : Verified (leaf row4 321350 533490 908730) (-753) (-79) 16384 :=
  ⟨(.split (.box (-1507) (-159) 32768) (.split (.box (-3015) (-315) 65536) (.box (-3015) (-313) 65536) (.box (-3013) (-315) 65536) (.box (-3013) (-313) 65536)) (.box (-1505) (-159) 32768) (.box (-1505) (-157) 32768)),by decide +kernel⟩

private theorem part4n178 : Verified (leaf row4 321350 533490 908730) (-3015) (-311) 65536 :=
  ⟨(.split (.box (-6031) (-623) 131072) (.box (-6031) (-621) 131072) (.box (-6029) (-623) 131072) (.box (-6029) (-621) 131072)),by decide +kernel⟩

private theorem part4n180 : Verified (leaf row4 321350 533490 908730) (-6031) (-619) 131072 :=
  ⟨(.split (.box (-12063) (-1239) 262144) (.box (-12063) (-1237) 262144) (.box (-12061) (-1239) 262144) (.split (.box (-24123) (-2475) 524288) (.box (-24123) (-2473) 524288) (.box (-24121) (-2475) 524288) (.box (-24121) (-2473) 524288))),by decide +kernel⟩

private theorem part4n181 : Verified (leaf row4 321350 533490 908730) (-6031) (-617) 131072 :=
  ⟨(.split (.split (.box (-24127) (-2471) 524288) (.box (-24127) (-2469) 524288) (.box (-24125) (-2471) 524288) (.box (-24125) (-2469) 524288)) (.box (-12063) (-1233) 262144) (.split (.box (-24123) (-2471) 524288) (.box (-24123) (-2469) 524288) (.box (-24121) (-2471) 524288) (.box (-24121) (-2469) 524288)) (.box (-12061) (-1233) 262144)),by decide +kernel⟩

private theorem part4n182 : Verified (leaf row4 321350 533490 908730) (-6029) (-619) 131072 :=
  ⟨(.split (.box (-12059) (-1239) 262144) (.split (.box (-24119) (-2475) 524288) (.box (-24119) (-2473) 524288) (.box (-24117) (-2475) 524288) (.box (-24117) (-2473) 524288)) (.box (-12057) (-1239) 262144) (.split (.box (-24115) (-2475) 524288) (.box (-24115) (-2473) 524288) (.box (-24113) (-2475) 524288) (.box (-24113) (-2473) 524288))),by decide +kernel⟩

private theorem part4n183 : Verified (leaf row4 321350 533490 908730) (-6029) (-617) 131072 :=
  ⟨(.split (.split (.box (-24119) (-2471) 524288) (.box (-24119) (-2469) 524288) (.box (-24117) (-2471) 524288) (.box (-24117) (-2469) 524288)) (.box (-12059) (-1233) 262144) (.box (-12057) (-1235) 262144) (.box (-12057) (-1233) 262144)),by decide +kernel⟩

private theorem part4n179 : Verified (leaf row4 321350 533490 908730) (-3015) (-309) 65536 :=
  branch (-3015) (-309) 65536 part4n180 part4n181 part4n182 part4n183

private theorem part4n184 : Verified (leaf row4 321350 533490 908730) (-3013) (-311) 65536 :=
  ⟨(.split (.box (-6027) (-623) 131072) (.box (-6027) (-621) 131072) (.box (-6025) (-623) 131072) (.box (-6025) (-621) 131072)),by decide +kernel⟩

private theorem part4n186 : Verified (leaf row4 321350 533490 908730) (-6027) (-619) 131072 :=
  ⟨(.split (.box (-12055) (-1239) 262144) (.box (-12055) (-1237) 262144) (.box (-12053) (-1239) 262144) (.box (-12053) (-1237) 262144)),by decide +kernel⟩

private theorem part4n187 : Verified (leaf row4 321350 533490 908730) (-6027) (-617) 131072 :=
  ⟨(.split (.box (-12055) (-1235) 262144) (.box (-12055) (-1233) 262144) (.box (-12053) (-1235) 262144) (.box (-12053) (-1233) 262144)),by decide +kernel⟩

private theorem part4n188 : Verified (leaf row4 321350 533490 908730) (-6025) (-619) 131072 :=
  ⟨(.split (.box (-12051) (-1239) 262144) (.box (-12051) (-1237) 262144) (.box (-12049) (-1239) 262144) (.box (-12049) (-1237) 262144)),by decide +kernel⟩

private theorem part4n189 : Verified (leaf row4 321350 533490 908730) (-6025) (-617) 131072 :=
  ⟨(.split (.box (-12051) (-1235) 262144) (.box (-12051) (-1233) 262144) (.box (-12049) (-1235) 262144) (.box (-12049) (-1233) 262144)),by decide +kernel⟩

private theorem part4n185 : Verified (leaf row4 321350 533490 908730) (-3013) (-309) 65536 :=
  branch (-3013) (-309) 65536 part4n186 part4n187 part4n188 part4n189

private theorem part4n177 : Verified (leaf row4 321350 533490 908730) (-1507) (-155) 32768 :=
  branch (-1507) (-155) 32768 part4n178 part4n179 part4n184 part4n185

private theorem part4n190 : Verified (leaf row4 321350 533490 908730) (-1507) (-153) 32768 :=
  ⟨(.split (.split (.box (-6031) (-615) 131072) (.box (-6031) (-613) 131072) (.box (-6029) (-615) 131072) (.box (-6029) (-613) 131072)) (.box (-3015) (-305) 65536) (.split (.box (-6027) (-615) 131072) (.box (-6027) (-613) 131072) (.box (-6025) (-615) 131072) (.box (-6025) (-613) 131072)) (.box (-3013) (-305) 65536)),by decide +kernel⟩

private theorem part4n192 : Verified (leaf row4 321350 533490 908730) (-3011) (-311) 65536 :=
  ⟨(.split (.box (-6023) (-623) 131072) (.box (-6023) (-621) 131072) (.box (-6021) (-623) 131072) (.box (-6021) (-621) 131072)),by decide +kernel⟩

private theorem part4n193 : Verified (leaf row4 321350 533490 908730) (-3011) (-309) 65536 :=
  ⟨(.split (.split (.box (-12047) (-1239) 262144) (.box (-12047) (-1237) 262144) (.box (-12045) (-1239) 262144) (.box (-12045) (-1237) 262144)) (.split (.box (-12047) (-1235) 262144) (.box (-12047) (-1233) 262144) (.box (-12045) (-1235) 262144) (.box (-12045) (-1233) 262144)) (.box (-6021) (-619) 131072) (.box (-6021) (-617) 131072)),by decide +kernel⟩

private theorem part4n194 : Verified (leaf row4 321350 533490 908730) (-3009) (-311) 65536 :=
  ⟨(.box (-3009) (-311) 65536),by decide +kernel⟩

private theorem part4n195 : Verified (leaf row4 321350 533490 908730) (-3009) (-309) 65536 :=
  ⟨(.split (.box (-6019) (-619) 131072) (.box (-6019) (-617) 131072) (.box (-6017) (-619) 131072) (.box (-6017) (-617) 131072)),by decide +kernel⟩

private theorem part4n191 : Verified (leaf row4 321350 533490 908730) (-1505) (-155) 32768 :=
  branch (-1505) (-155) 32768 part4n192 part4n193 part4n194 part4n195

private theorem part4n196 : Verified (leaf row4 321350 533490 908730) (-1505) (-153) 32768 :=
  ⟨(.split (.split (.box (-6023) (-615) 131072) (.box (-6023) (-613) 131072) (.box (-6021) (-615) 131072) (.box (-6021) (-613) 131072)) (.box (-3011) (-305) 65536) (.split (.box (-6019) (-615) 131072) (.box (-6019) (-613) 131072) (.box (-6017) (-615) 131072) (.box (-6017) (-613) 131072)) (.box (-3009) (-305) 65536)),by decide +kernel⟩

private theorem part4n176 : Verified (leaf row4 321350 533490 908730) (-753) (-77) 16384 :=
  branch (-753) (-77) 16384 part4n177 part4n190 part4n191 part4n196

private theorem part4n156 : Verified (leaf row4 321350 533490 908730) (-377) (-39) 8192 :=
  branch (-377) (-39) 8192 part4n157 part4n158 part4n175 part4n176

private theorem part4n197 : Verified (leaf row4 321350 533490 908730) (-377) (-37) 8192 :=
  ⟨(.split (.split (.box (-1511) (-151) 32768) (.box (-1511) (-149) 32768) (.box (-1509) (-151) 32768) (.box (-1509) (-149) 32768)) (.box (-755) (-73) 16384) (.split (.box (-1507) (-151) 32768) (.box (-1507) (-149) 32768) (.box (-1505) (-151) 32768) (.box (-1505) (-149) 32768)) (.box (-753) (-73) 16384)),by decide +kernel⟩

private theorem part4n145 : Verified (leaf row4 321350 533490 908730) (-189) (-19) 4096 :=
  branch (-189) (-19) 4096 part4n146 part4n155 part4n156 part4n197

private theorem part4n198 : Verified (leaf row4 321350 533490 908730) (-189) (-17) 4096 :=
  ⟨(.split (.box (-379) (-35) 8192) (.box (-379) (-33) 8192) (.box (-377) (-35) 8192) (.box (-377) (-33) 8192)),by decide +kernel⟩

private theorem part4n134 : Verified (leaf row4 321350 533490 908730) (-95) (-9) 2048 :=
  branch (-95) (-9) 2048 part4n135 part4n144 part4n145 part4n198

private theorem part4n199 : Verified (leaf row4 321350 533490 908730) (-93) (-11) 2048 :=
  ⟨(.split (.box (-187) (-23) 4096) (.split (.box (-375) (-43) 8192) (.split (.box (-751) (-83) 16384) (.box (-751) (-81) 16384) (.box (-749) (-83) 16384) (.box (-749) (-81) 16384)) (.box (-373) (-43) 8192) (.box (-373) (-41) 8192)) (.box (-185) (-23) 4096) (.split (.box (-371) (-43) 8192) (.box (-371) (-41) 8192) (.box (-369) (-43) 8192) (.box (-369) (-41) 8192))),by decide +kernel⟩

private theorem part4n203 : Verified (leaf row4 321350 533490 908730) (-751) (-79) 16384 :=
  ⟨(.split (.box (-1503) (-159) 32768) (.box (-1503) (-157) 32768) (.box (-1501) (-159) 32768) (.box (-1501) (-157) 32768)),by decide +kernel⟩

private theorem part4n205 : Verified (leaf row4 321350 533490 908730) (-1503) (-155) 32768 :=
  ⟨(.split (.box (-3007) (-311) 65536) (.split (.box (-6015) (-619) 131072) (.box (-6015) (-617) 131072) (.box (-6013) (-619) 131072) (.box (-6013) (-617) 131072)) (.box (-3005) (-311) 65536) (.box (-3005) (-309) 65536)),by decide +kernel⟩

private theorem part4n206 : Verified (leaf row4 321350 533490 908730) (-1503) (-153) 32768 :=
  ⟨(.split (.split (.box (-6015) (-615) 131072) (.box (-6015) (-613) 131072) (.box (-6013) (-615) 131072) (.box (-6013) (-613) 131072)) (.box (-3007) (-305) 65536) (.box (-3005) (-307) 65536) (.box (-3005) (-305) 65536)),by decide +kernel⟩

private theorem part4n207 : Verified (leaf row4 321350 533490 908730) (-1501) (-155) 32768 :=
  ⟨(.split (.box (-3003) (-311) 65536) (.box (-3003) (-309) 65536) (.box (-3001) (-311) 65536) (.box (-3001) (-309) 65536)),by decide +kernel⟩

private theorem part4n208 : Verified (leaf row4 321350 533490 908730) (-1501) (-153) 32768 :=
  ⟨(.split (.box (-3003) (-307) 65536) (.box (-3003) (-305) 65536) (.box (-3001) (-307) 65536) (.box (-3001) (-305) 65536)),by decide +kernel⟩

private theorem part4n204 : Verified (leaf row4 321350 533490 908730) (-751) (-77) 16384 :=
  branch (-751) (-77) 16384 part4n205 part4n206 part4n207 part4n208

private theorem part4n209 : Verified (leaf row4 321350 533490 908730) (-749) (-79) 16384 :=
  ⟨(.split (.box (-1499) (-159) 32768) (.box (-1499) (-157) 32768) (.box (-1497) (-159) 32768) (.box (-1497) (-157) 32768)),by decide +kernel⟩

private theorem part4n210 : Verified (leaf row4 321350 533490 908730) (-749) (-77) 16384 :=
  ⟨(.split (.split (.box (-2999) (-311) 65536) (.box (-2999) (-309) 65536) (.box (-2997) (-311) 65536) (.box (-2997) (-309) 65536)) (.split (.box (-2999) (-307) 65536) (.box (-2999) (-305) 65536) (.box (-2997) (-307) 65536) (.box (-2997) (-305) 65536)) (.box (-1497) (-155) 32768) (.box (-1497) (-153) 32768)),by decide +kernel⟩

private theorem part4n202 : Verified (leaf row4 321350 533490 908730) (-375) (-39) 8192 :=
  branch (-375) (-39) 8192 part4n203 part4n204 part4n209 part4n210

private theorem part4n211 : Verified (leaf row4 321350 533490 908730) (-375) (-37) 8192 :=
  ⟨(.split (.split (.box (-1503) (-151) 32768) (.box (-1503) (-149) 32768) (.box (-1501) (-151) 32768) (.box (-1501) (-149) 32768)) (.box (-751) (-73) 16384) (.split (.box (-1499) (-151) 32768) (.box (-1499) (-149) 32768) (.box (-1497) (-151) 32768) (.box (-1497) (-149) 32768)) (.box (-749) (-73) 16384)),by decide +kernel⟩

private theorem part4n212 : Verified (leaf row4 321350 533490 908730) (-373) (-39) 8192 :=
  ⟨(.split (.box (-747) (-79) 16384) (.split (.box (-1495) (-155) 32768) (.box (-1495) (-153) 32768) (.box (-1493) (-155) 32768) (.box (-1493) (-153) 32768)) (.box (-745) (-79) 16384) (.split (.box (-1491) (-155) 32768) (.box (-1491) (-153) 32768) (.box (-1489) (-155) 32768) (.box (-1489) (-153) 32768))),by decide +kernel⟩

private theorem part4n213 : Verified (leaf row4 321350 533490 908730) (-373) (-37) 8192 :=
  ⟨(.split (.split (.box (-1495) (-151) 32768) (.box (-1495) (-149) 32768) (.box (-1493) (-151) 32768) (.box (-1493) (-149) 32768)) (.box (-747) (-73) 16384) (.split (.box (-1491) (-151) 32768) (.box (-1491) (-149) 32768) (.box (-1489) (-151) 32768) (.box (-1489) (-149) 32768)) (.box (-745) (-73) 16384)),by decide +kernel⟩

private theorem part4n201 : Verified (leaf row4 321350 533490 908730) (-187) (-19) 4096 :=
  branch (-187) (-19) 4096 part4n202 part4n211 part4n212 part4n213

private theorem part4n214 : Verified (leaf row4 321350 533490 908730) (-187) (-17) 4096 :=
  ⟨(.split (.box (-375) (-35) 8192) (.box (-375) (-33) 8192) (.box (-373) (-35) 8192) (.box (-373) (-33) 8192)),by decide +kernel⟩

private theorem part4n216 : Verified (leaf row4 321350 533490 908730) (-371) (-39) 8192 :=
  ⟨(.split (.box (-743) (-79) 16384) (.box (-743) (-77) 16384) (.box (-741) (-79) 16384) (.box (-741) (-77) 16384)),by decide +kernel⟩

private theorem part4n217 : Verified (leaf row4 321350 533490 908730) (-371) (-37) 8192 :=
  ⟨(.split (.box (-743) (-75) 16384) (.box (-743) (-73) 16384) (.box (-741) (-75) 16384) (.box (-741) (-73) 16384)),by decide +kernel⟩

private theorem part4n218 : Verified (leaf row4 321350 533490 908730) (-369) (-39) 8192 :=
  ⟨(.split (.box (-739) (-79) 16384) (.box (-739) (-77) 16384) (.box (-737) (-79) 16384) (.box (-737) (-77) 16384)),by decide +kernel⟩

private theorem part4n219 : Verified (leaf row4 321350 533490 908730) (-369) (-37) 8192 :=
  ⟨(.split (.box (-739) (-75) 16384) (.box (-739) (-73) 16384) (.box (-737) (-75) 16384) (.box (-737) (-73) 16384)),by decide +kernel⟩

private theorem part4n215 : Verified (leaf row4 321350 533490 908730) (-185) (-19) 4096 :=
  branch (-185) (-19) 4096 part4n216 part4n217 part4n218 part4n219

private theorem part4n220 : Verified (leaf row4 321350 533490 908730) (-185) (-17) 4096 :=
  ⟨(.split (.box (-371) (-35) 8192) (.box (-371) (-33) 8192) (.box (-369) (-35) 8192) (.box (-369) (-33) 8192)),by decide +kernel⟩

private theorem part4n200 : Verified (leaf row4 321350 533490 908730) (-93) (-9) 2048 :=
  branch (-93) (-9) 2048 part4n201 part4n214 part4n215 part4n220

private theorem part4n128 : Verified (leaf row4 321350 533490 908730) (-47) (-5) 1024 :=
  branch (-47) (-5) 1024 part4n129 part4n134 part4n199 part4n200

private theorem part4n221 : Verified (leaf row4 321350 533490 908730) (-45) (-7) 1024 :=
  ⟨(.split (.box (-91) (-15) 2048) (.box (-91) (-13) 2048) (.box (-89) (-15) 2048) (.box (-89) (-13) 2048)),by decide +kernel⟩

private theorem part4n223 : Verified (leaf row4 321350 533490 908730) (-91) (-11) 2048 :=
  ⟨(.split (.box (-183) (-23) 4096) (.split (.box (-367) (-43) 8192) (.box (-367) (-41) 8192) (.box (-365) (-43) 8192) (.box (-365) (-41) 8192)) (.box (-181) (-23) 4096) (.box (-181) (-21) 4096)),by decide +kernel⟩

private theorem part4n225 : Verified (leaf row4 321350 533490 908730) (-183) (-19) 4096 :=
  ⟨(.split (.split (.box (-735) (-79) 16384) (.box (-735) (-77) 16384) (.box (-733) (-79) 16384) (.box (-733) (-77) 16384)) (.box (-367) (-37) 8192) (.box (-365) (-39) 8192) (.box (-365) (-37) 8192)),by decide +kernel⟩

private theorem part4n226 : Verified (leaf row4 321350 533490 908730) (-183) (-17) 4096 :=
  ⟨(.split (.box (-367) (-35) 8192) (.box (-367) (-33) 8192) (.box (-365) (-35) 8192) (.box (-365) (-33) 8192)),by decide +kernel⟩

private theorem part4n227 : Verified (leaf row4 321350 533490 908730) (-181) (-19) 4096 :=
  ⟨(.split (.box (-363) (-39) 8192) (.box (-363) (-37) 8192) (.box (-361) (-39) 8192) (.box (-361) (-37) 8192)),by decide +kernel⟩

private theorem part4n228 : Verified (leaf row4 321350 533490 908730) (-181) (-17) 4096 :=
  ⟨(.split (.box (-363) (-35) 8192) (.box (-363) (-33) 8192) (.box (-361) (-35) 8192) (.box (-361) (-33) 8192)),by decide +kernel⟩

private theorem part4n224 : Verified (leaf row4 321350 533490 908730) (-91) (-9) 2048 :=
  branch (-91) (-9) 2048 part4n225 part4n226 part4n227 part4n228

private theorem part4n229 : Verified (leaf row4 321350 533490 908730) (-89) (-11) 2048 :=
  ⟨(.split (.box (-179) (-23) 4096) (.box (-179) (-21) 4096) (.box (-177) (-23) 4096) (.box (-177) (-21) 4096)),by decide +kernel⟩

private theorem part4n230 : Verified (leaf row4 321350 533490 908730) (-89) (-9) 2048 :=
  ⟨(.split (.split (.box (-359) (-39) 8192) (.box (-359) (-37) 8192) (.box (-357) (-39) 8192) (.box (-357) (-37) 8192)) (.box (-179) (-17) 4096) (.box (-177) (-19) 4096) (.box (-177) (-17) 4096)),by decide +kernel⟩

private theorem part4n222 : Verified (leaf row4 321350 533490 908730) (-45) (-5) 1024 :=
  branch (-45) (-5) 1024 part4n223 part4n224 part4n229 part4n230

private theorem part4n126 : Verified (leaf row4 321350 533490 908730) (-23) (-3) 512 :=
  branch (-23) (-3) 512 part4n127 part4n128 part4n221 part4n222

private theorem part4n232 : Verified (leaf row4 321350 533490 908730) (-47) (-3) 1024 :=
  ⟨(.split (.split (.box (-191) (-15) 4096) (.box (-191) (-13) 4096) (.box (-189) (-15) 4096) (.box (-189) (-13) 4096)) (.box (-95) (-5) 2048) (.split (.box (-187) (-15) 4096) (.box (-187) (-13) 4096) (.box (-185) (-15) 4096) (.box (-185) (-13) 4096)) (.box (-93) (-5) 2048)),by decide +kernel⟩

private theorem part4n233 : Verified (leaf row4 321350 533490 908730) (-47) (-1) 1024 :=
  ⟨(.box (-47) (-1) 1024),by decide +kernel⟩

private theorem part4n234 : Verified (leaf row4 321350 533490 908730) (-45) (-3) 1024 :=
  ⟨(.split (.split (.box (-183) (-15) 4096) (.box (-183) (-13) 4096) (.box (-181) (-15) 4096) (.box (-181) (-13) 4096)) (.box (-91) (-5) 2048) (.split (.box (-179) (-15) 4096) (.box (-179) (-13) 4096) (.box (-177) (-15) 4096) (.box (-177) (-13) 4096)) (.box (-89) (-5) 2048)),by decide +kernel⟩

private theorem part4n235 : Verified (leaf row4 321350 533490 908730) (-45) (-1) 1024 :=
  ⟨(.box (-45) (-1) 1024),by decide +kernel⟩

private theorem part4n231 : Verified (leaf row4 321350 533490 908730) (-23) (-1) 512 :=
  branch (-23) (-1) 512 part4n232 part4n233 part4n234 part4n235

private theorem part4n237 : Verified (leaf row4 321350 533490 908730) (-43) (-7) 1024 :=
  ⟨(.box (-43) (-7) 1024),by decide +kernel⟩

private theorem part4n238 : Verified (leaf row4 321350 533490 908730) (-43) (-5) 1024 :=
  ⟨(.split (.split (.box (-175) (-23) 4096) (.box (-175) (-21) 4096) (.box (-173) (-23) 4096) (.box (-173) (-21) 4096)) (.split (.box (-175) (-19) 4096) (.box (-175) (-17) 4096) (.box (-173) (-19) 4096) (.box (-173) (-17) 4096)) (.box (-85) (-11) 2048) (.split (.box (-171) (-19) 4096) (.box (-171) (-17) 4096) (.box (-169) (-19) 4096) (.box (-169) (-17) 4096))),by decide +kernel⟩

private theorem part4n239 : Verified (leaf row4 321350 533490 908730) (-41) (-7) 1024 :=
  ⟨(.box (-41) (-7) 1024),by decide +kernel⟩

private theorem part4n240 : Verified (leaf row4 321350 533490 908730) (-41) (-5) 1024 :=
  ⟨(.split (.box (-83) (-11) 2048) (.box (-83) (-9) 2048) (.box (-81) (-11) 2048) (.box (-81) (-9) 2048)),by decide +kernel⟩

private theorem part4n236 : Verified (leaf row4 321350 533490 908730) (-21) (-3) 512 :=
  branch (-21) (-3) 512 part4n237 part4n238 part4n239 part4n240

private theorem part4n241 : Verified (leaf row4 321350 533490 908730) (-21) (-1) 512 :=
  ⟨(.split (.split (.split (.box (-175) (-15) 4096) (.box (-175) (-13) 4096) (.box (-173) (-15) 4096) (.box (-173) (-13) 4096)) (.box (-87) (-5) 2048) (.box (-85) (-7) 2048) (.box (-85) (-5) 2048)) (.box (-43) (-1) 1024) (.split (.box (-83) (-7) 2048) (.box (-83) (-5) 2048) (.box (-81) (-7) 2048) (.box (-81) (-5) 2048)) (.box (-41) (-1) 1024)),by decide +kernel⟩

private theorem part4n125 : Verified (leaf row4 321350 533490 908730) (-11) (-1) 256 :=
  branch (-11) (-1) 256 part4n126 part4n231 part4n236 part4n241

private theorem part4n242 : Verified (leaf row4 321350 533490 908730) (-9) (-3) 256 :=
  ⟨(.split (.box (-19) (-7) 512) (.split (.box (-39) (-11) 1024) (.box (-39) (-9) 1024) (.box (-37) (-11) 1024) (.box (-37) (-9) 1024)) (.box (-17) (-7) 512) (.split (.box (-35) (-11) 1024) (.box (-35) (-9) 1024) (.box (-33) (-11) 1024) (.box (-33) (-9) 1024))),by decide +kernel⟩

private theorem part4n244 : Verified (leaf row4 321350 533490 908730) (-19) (-3) 512 :=
  ⟨(.split (.box (-39) (-7) 1024) (.split (.box (-79) (-11) 2048) (.box (-79) (-9) 2048) (.box (-77) (-11) 2048) (.box (-77) (-9) 2048)) (.box (-37) (-7) 1024) (.box (-37) (-5) 1024)),by decide +kernel⟩

private theorem part4n245 : Verified (leaf row4 321350 533490 908730) (-19) (-1) 512 :=
  ⟨(.split (.split (.box (-79) (-7) 2048) (.box (-79) (-5) 2048) (.box (-77) (-7) 2048) (.box (-77) (-5) 2048)) (.box (-39) (-1) 1024) (.box (-37) (-3) 1024) (.box (-37) (-1) 1024)),by decide +kernel⟩

private theorem part4n246 : Verified (leaf row4 321350 533490 908730) (-17) (-3) 512 :=
  ⟨(.split (.box (-35) (-7) 1024) (.box (-35) (-5) 1024) (.box (-33) (-7) 1024) (.box (-33) (-5) 1024)),by decide +kernel⟩

private theorem part4n247 : Verified (leaf row4 321350 533490 908730) (-17) (-1) 512 :=
  ⟨(.split (.box (-35) (-3) 1024) (.box (-35) (-1) 1024) (.box (-33) (-3) 1024) (.box (-33) (-1) 1024)),by decide +kernel⟩

private theorem part4n243 : Verified (leaf row4 321350 533490 908730) (-9) (-1) 256 :=
  branch (-9) (-1) 256 part4n244 part4n245 part4n246 part4n247

private theorem part4n123 : Verified (leaf row4 321350 533490 908730) (-5) (-1) 128 :=
  branch (-5) (-1) 128 part4n124 part4n125 part4n242 part4n243

private theorem part4n83 : Verified (leaf row4 321350 533490 908730) (-3) (-1) 64 :=
  branch (-3) (-1) 64 part4n84 part4n85 part4n118 part4n123

private theorem part4n248 : Verified (leaf row4 321350 533490 908730) (-1) (-3) 64 :=
  ⟨(.split (.box (-3) (-7) 128) (.split (.box (-7) (-11) 256) (.split (.box (-15) (-19) 512) (.box (-15) (-17) 512) (.box (-13) (-19) 512) (.box (-13) (-17) 512)) (.box (-5) (-11) 256) (.box (-5) (-9) 256)) (.box (-1) (-7) 128) (.box (-1) (-5) 128)),by decide +kernel⟩

private theorem part4n250 : Verified (leaf row4 321350 533490 908730) (-3) (-3) 128 :=
  ⟨(.split (.split (.box (-15) (-15) 512) (.box (-15) (-13) 512) (.box (-13) (-15) 512) (.box (-13) (-13) 512)) (.split (.box (-15) (-11) 512) (.box (-15) (-9) 512) (.box (-13) (-11) 512) (.box (-13) (-9) 512)) (.split (.box (-11) (-15) 512) (.box (-11) (-13) 512) (.box (-9) (-15) 512) (.box (-9) (-13) 512)) (.split (.box (-11) (-11) 512) (.box (-11) (-9) 512) (.box (-9) (-11) 512) (.box (-9) (-9) 512))),by decide +kernel⟩

private theorem part4n252 : Verified (leaf row4 321350 533490 908730) (-7) (-3) 256 :=
  ⟨(.split (.box (-15) (-7) 512) (.box (-15) (-5) 512) (.box (-13) (-7) 512) (.box (-13) (-5) 512)),by decide +kernel⟩

private theorem part4n254 : Verified (leaf row4 321350 533490 908730) (-15) (-3) 512 :=
  ⟨(.split (.box (-31) (-7) 1024) (.box (-31) (-5) 1024) (.box (-29) (-7) 1024) (.box (-29) (-5) 1024)),by decide +kernel⟩

private theorem part4n255 : Verified (leaf row4 321350 533490 908730) (-15) (-1) 512 :=
  ⟨(.split (.box (-31) (-3) 1024) (.box (-31) (-1) 1024) (.box (-29) (-3) 1024) (.box (-29) (-1) 1024)),by decide +kernel⟩

private theorem part4n256 : Verified (leaf row4 321350 533490 908730) (-13) (-3) 512 :=
  ⟨(.split (.box (-27) (-7) 1024) (.box (-27) (-5) 1024) (.box (-25) (-7) 1024) (.box (-25) (-5) 1024)),by decide +kernel⟩

private theorem part4n257 : Verified (leaf row4 321350 533490 908730) (-13) (-1) 512 :=
  ⟨(.split (.box (-27) (-3) 1024) (.box (-27) (-1) 1024) (.box (-25) (-3) 1024) (.box (-25) (-1) 1024)),by decide +kernel⟩

private theorem part4n253 : Verified (leaf row4 321350 533490 908730) (-7) (-1) 256 :=
  branch (-7) (-1) 256 part4n254 part4n255 part4n256 part4n257

private theorem part4n258 : Verified (leaf row4 321350 533490 908730) (-5) (-3) 256 :=
  ⟨(.split (.box (-11) (-7) 512) (.box (-11) (-5) 512) (.box (-9) (-7) 512) (.split (.box (-19) (-11) 1024) (.box (-19) (-9) 1024) (.box (-17) (-11) 1024) (.box (-17) (-9) 1024))),by decide +kernel⟩

private theorem part4n260 : Verified (leaf row4 321350 533490 908730) (-11) (-3) 512 :=
  ⟨(.split (.box (-23) (-7) 1024) (.box (-23) (-5) 1024) (.box (-21) (-7) 1024) (.box (-21) (-5) 1024)),by decide +kernel⟩

private theorem part4n261 : Verified (leaf row4 321350 533490 908730) (-11) (-1) 512 :=
  ⟨(.split (.box (-23) (-3) 1024) (.box (-23) (-1) 1024) (.box (-21) (-3) 1024) (.box (-21) (-1) 1024)),by decide +kernel⟩

private theorem part4n262 : Verified (leaf row4 321350 533490 908730) (-9) (-3) 512 :=
  ⟨(.split (.box (-19) (-7) 1024) (.box (-19) (-5) 1024) (.box (-17) (-7) 1024) (.box (-17) (-5) 1024)),by decide +kernel⟩

private theorem part4n263 : Verified (leaf row4 321350 533490 908730) (-9) (-1) 512 :=
  ⟨(.split (.box (-19) (-3) 1024) (.box (-19) (-1) 1024) (.box (-17) (-3) 1024) (.box (-17) (-1) 1024)),by decide +kernel⟩

private theorem part4n259 : Verified (leaf row4 321350 533490 908730) (-5) (-1) 256 :=
  branch (-5) (-1) 256 part4n260 part4n261 part4n262 part4n263

private theorem part4n251 : Verified (leaf row4 321350 533490 908730) (-3) (-1) 128 :=
  branch (-3) (-1) 128 part4n252 part4n253 part4n258 part4n259

private theorem part4n264 : Verified (leaf row4 321350 533490 908730) (-1) (-3) 128 :=
  ⟨(.split (.box (-3) (-7) 256) (.split (.box (-7) (-11) 512) (.box (-7) (-9) 512) (.box (-5) (-11) 512) (.box (-5) (-9) 512)) (.box (-1) (-7) 256) (.box (-1) (-5) 256)),by decide +kernel⟩

private theorem part4n266 : Verified (leaf row4 321350 533490 908730) (-3) (-3) 256 :=
  ⟨(.split (.box (-7) (-7) 512) (.split (.box (-15) (-11) 1024) (.box (-15) (-9) 1024) (.box (-13) (-11) 1024) (.box (-13) (-9) 1024)) (.split (.box (-11) (-15) 1024) (.box (-11) (-13) 1024) (.box (-9) (-15) 1024) (.box (-9) (-13) 1024)) (.split (.box (-11) (-11) 1024) (.box (-11) (-9) 1024) (.box (-9) (-11) 1024) (.box (-9) (-9) 1024))),by decide +kernel⟩

private theorem part4n268 : Verified (leaf row4 321350 533490 908730) (-7) (-3) 512 :=
  ⟨(.split (.box (-15) (-7) 1024) (.box (-15) (-5) 1024) (.box (-13) (-7) 1024) (.box (-13) (-5) 1024)),by decide +kernel⟩

private theorem part4n269 : Verified (leaf row4 321350 533490 908730) (-7) (-1) 512 :=
  ⟨(.split (.box (-15) (-3) 1024) (.box (-15) (-1) 1024) (.box (-13) (-3) 1024) (.box (-13) (-1) 1024)),by decide +kernel⟩

private theorem part4n270 : Verified (leaf row4 321350 533490 908730) (-5) (-3) 512 :=
  ⟨(.split (.box (-11) (-7) 1024) (.box (-11) (-5) 1024) (.box (-9) (-7) 1024) (.box (-9) (-5) 1024)),by decide +kernel⟩

private theorem part4n271 : Verified (leaf row4 321350 533490 908730) (-5) (-1) 512 :=
  ⟨(.split (.box (-11) (-3) 1024) (.box (-11) (-1) 1024) (.box (-9) (-3) 1024) (.box (-9) (-1) 1024)),by decide +kernel⟩

private theorem part4n267 : Verified (leaf row4 321350 533490 908730) (-3) (-1) 256 :=
  branch (-3) (-1) 256 part4n268 part4n269 part4n270 part4n271

private theorem part4n272 : Verified (leaf row4 321350 533490 908730) (-1) (-3) 256 :=
  ⟨(.split (.box (-3) (-7) 512) (.split (.box (-7) (-11) 1024) (.box (-7) (-9) 1024) (.box (-5) (-11) 1024) (.box (-5) (-9) 1024)) (.box (-1) (-7) 512) (.box (-1) (-5) 512)),by decide +kernel⟩

private theorem part4n274 : Verified (leaf row4 321350 533490 908730) (-3) (-3) 512 :=
  ⟨(.split (.box (-7) (-7) 1024) (.box (-7) (-5) 1024) (.box (-5) (-7) 1024) (.split (.box (-11) (-11) 2048) (.box (-11) (-9) 2048) (.box (-9) (-11) 2048) (.box (-9) (-9) 2048))),by decide +kernel⟩

private theorem part4n275 : Verified (leaf row4 321350 533490 908730) (-3) (-1) 512 :=
  ⟨(.split (.box (-7) (-3) 1024) (.box (-7) (-1) 1024) (.split (.box (-11) (-7) 2048) (.box (-11) (-5) 2048) (.box (-9) (-7) 2048) (.box (-9) (-5) 2048)) (.box (-5) (-1) 1024)),by decide +kernel⟩

private theorem part4n276 : Verified (leaf row4 321350 533490 908730) (-1) (-3) 512 :=
  ⟨(.split (.box (-3) (-7) 1024) (.split (.box (-7) (-11) 2048) (.box (-7) (-9) 2048) (.box (-5) (-11) 2048) (.box (-5) (-9) 2048)) (.box (-1) (-7) 1024) (.box (-1) (-5) 1024)),by decide +kernel⟩

private theorem part4n278 : Verified (leaf row4 321350 533490 908730) (-3) (-3) 1024 :=
  ⟨(.split (.box (-7) (-7) 2048) (.box (-7) (-5) 2048) (.box (-5) (-7) 2048) (.box (-5) (-5) 2048)),by decide +kernel⟩

private theorem part4n280 : Verified (leaf row4 321350 533490 908730) (-7) (-3) 2048 :=
  ⟨(.box (-7) (-3) 2048),by decide +kernel⟩

private theorem part4n281 : Verified (leaf row4 321350 533490 908730) (-7) (-1) 2048 :=
  ⟨(.box (-7) (-1) 2048),by decide +kernel⟩

private theorem part4n282 : Verified (leaf row4 321350 533490 908730) (-5) (-3) 2048 :=
  ⟨(.split (.box (-11) (-7) 4096) (.box (-11) (-5) 4096) (.box (-9) (-7) 4096) (.split (.box (-19) (-11) 8192) (.box (-19) (-9) 8192) (.box (-17) (-11) 8192) (.box (-17) (-9) 8192))),by decide +kernel⟩

private theorem part4n283 : Verified (leaf row4 321350 533490 908730) (-5) (-1) 2048 :=
  ⟨(.split (.box (-11) (-3) 4096) (.box (-11) (-1) 4096) (.split (.box (-19) (-7) 8192) (.box (-19) (-5) 8192) (.box (-17) (-7) 8192) (.box (-17) (-5) 8192)) (.split (.box (-19) (-3) 8192) (.box (-19) (-1) 8192) (.box (-17) (-3) 8192) (.box (-17) (-1) 8192))),by decide +kernel⟩

private theorem part4n279 : Verified (leaf row4 321350 533490 908730) (-3) (-1) 1024 :=
  branch (-3) (-1) 1024 part4n280 part4n281 part4n282 part4n283

private theorem part4n284 : Verified (leaf row4 321350 533490 908730) (-1) (-3) 1024 :=
  ⟨(.split (.box (-3) (-7) 2048) (.split (.box (-7) (-11) 4096) (.box (-7) (-9) 4096) (.box (-5) (-11) 4096) (.box (-5) (-9) 4096)) (.box (-1) (-7) 2048) (.box (-1) (-5) 2048)),by decide +kernel⟩

private theorem part4n286 : Verified (leaf row4 321350 533490 908730) (-3) (-3) 2048 :=
  ⟨(.split (.box (-7) (-7) 4096) (.split (.box (-15) (-11) 8192) (.box (-15) (-9) 8192) (.box (-13) (-11) 8192) (.box (-13) (-9) 8192)) (.box (-5) (-7) 4096) (.split (.box (-11) (-11) 8192) (.box (-11) (-9) 8192) (.box (-9) (-11) 8192) (.box (-9) (-9) 8192))),by decide +kernel⟩

private theorem part4n288 : Verified (leaf row4 321350 533490 908730) (-7) (-3) 4096 :=
  ⟨(.split (.box (-15) (-7) 8192) (.split (.box (-31) (-11) 16384) (.box (-31) (-9) 16384) (.box (-29) (-11) 16384) (.box (-29) (-9) 16384)) (.split (.box (-27) (-15) 16384) (.box (-27) (-13) 16384) (.box (-25) (-15) 16384) (.box (-25) (-13) 16384)) (.split (.box (-27) (-11) 16384) (.box (-27) (-9) 16384) (.box (-25) (-11) 16384) (.box (-25) (-9) 16384))),by decide +kernel⟩

private theorem part4n289 : Verified (leaf row4 321350 533490 908730) (-7) (-1) 4096 :=
  ⟨(.split (.split (.box (-31) (-7) 16384) (.box (-31) (-5) 16384) (.box (-29) (-7) 16384) (.box (-29) (-5) 16384)) (.box (-15) (-1) 8192) (.split (.box (-27) (-7) 16384) (.box (-27) (-5) 16384) (.box (-25) (-7) 16384) (.box (-25) (-5) 16384)) (.split (.box (-27) (-3) 16384) (.box (-27) (-1) 16384) (.box (-25) (-3) 16384) (.box (-25) (-1) 16384))),by decide +kernel⟩

private theorem part4n290 : Verified (leaf row4 321350 533490 908730) (-5) (-3) 4096 :=
  ⟨(.split (.box (-11) (-7) 8192) (.split (.box (-23) (-11) 16384) (.box (-23) (-9) 16384) (.box (-21) (-11) 16384) (.box (-21) (-9) 16384)) (.box (-9) (-7) 8192) (.box (-9) (-5) 8192)),by decide +kernel⟩

private theorem part4n292 : Verified (leaf row4 321350 533490 908730) (-11) (-3) 8192 :=
  ⟨(.split (.box (-23) (-7) 16384) (.box (-23) (-5) 16384) (.box (-21) (-7) 16384) (.box (-21) (-5) 16384)),by decide +kernel⟩

private theorem part4n293 : Verified (leaf row4 321350 533490 908730) (-11) (-1) 8192 :=
  ⟨(.split (.box (-23) (-3) 16384) (.box (-23) (-1) 16384) (.box (-21) (-3) 16384) (.split (.box (-43) (-3) 32768) (.box (-43) (-1) 32768) (.box (-41) (-3) 32768) (.box (-41) (-1) 32768))),by decide +kernel⟩

private theorem part4n294 : Verified (leaf row4 321350 533490 908730) (-9) (-3) 8192 :=
  ⟨(.box (-9) (-3) 8192),by decide +kernel⟩

private theorem part4n295 : Verified (leaf row4 321350 533490 908730) (-9) (-1) 8192 :=
  ⟨(.split (.box (-19) (-3) 16384) (.box (-19) (-1) 16384) (.box (-17) (-3) 16384) (.box (-17) (-1) 16384)),by decide +kernel⟩

private theorem part4n291 : Verified (leaf row4 321350 533490 908730) (-5) (-1) 4096 :=
  branch (-5) (-1) 4096 part4n292 part4n293 part4n294 part4n295

private theorem part4n287 : Verified (leaf row4 321350 533490 908730) (-3) (-1) 2048 :=
  branch (-3) (-1) 2048 part4n288 part4n289 part4n290 part4n291

private theorem part4n296 : Verified (leaf row4 321350 533490 908730) (-1) (-3) 2048 :=
  ⟨(.split (.box (-3) (-7) 4096) (.box (-3) (-5) 4096) (.box (-1) (-7) 4096) (.box (-1) (-5) 4096)),by decide +kernel⟩

private theorem part4n297 : Verified (leaf row4 321350 533490 908730) (-1) (-1) 2048 :=
  ⟨(.split (.box (-3) (-3) 4096) (.split (.box (-7) (-3) 8192) (.box (-7) (-1) 8192) (.box (-5) (-3) 8192) (.box (-5) (-1) 8192)) (.box (-1) (-3) 4096) (.box (-1) (-1) 4096)),by decide +kernel⟩

private theorem part4n285 : Verified (leaf row4 321350 533490 908730) (-1) (-1) 1024 :=
  branch (-1) (-1) 1024 part4n286 part4n287 part4n296 part4n297

private theorem part4n277 : Verified (leaf row4 321350 533490 908730) (-1) (-1) 512 :=
  branch (-1) (-1) 512 part4n278 part4n279 part4n284 part4n285

private theorem part4n273 : Verified (leaf row4 321350 533490 908730) (-1) (-1) 256 :=
  branch (-1) (-1) 256 part4n274 part4n275 part4n276 part4n277

private theorem part4n265 : Verified (leaf row4 321350 533490 908730) (-1) (-1) 128 :=
  branch (-1) (-1) 128 part4n266 part4n267 part4n272 part4n273

private theorem part4n249 : Verified (leaf row4 321350 533490 908730) (-1) (-1) 64 :=
  branch (-1) (-1) 64 part4n250 part4n251 part4n264 part4n265

private theorem part4n77 : Verified (leaf row4 321350 533490 908730) (-1) (-1) 32 :=
  branch (-1) (-1) 32 part4n78 part4n83 part4n248 part4n249

private theorem part4n45 : Verified (leaf row4 321350 533490 908730) (-1) (-1) 16 :=
  branch (-1) (-1) 16 part4n46 part4n51 part4n76 part4n77

private theorem part4n21 : Verified (leaf row4 321350 533490 908730) (-1) (-1) 8 :=
  branch (-1) (-1) 8 part4n22 part4n23 part4n44 part4n45

private theorem part4n5 : Verified (leaf row4 321350 533490 908730) (-1) (-1) 4 :=
  branch (-1) (-1) 4 part4n6 part4n7 part4n20 part4n21

private theorem part4n1 : Verified (leaf row4 321350 533490 908730) (-1) (-1) 2 :=
  branch (-1) (-1) 2 part4n2 part4n3 part4n4 part4n5

private theorem part4n299 : Verified (leaf row4 321350 533490 908730) (-3) 1 4 :=
  ⟨(.box (-3) 1 4),by decide +kernel⟩

private theorem part4n300 : Verified (leaf row4 321350 533490 908730) (-3) 3 4 :=
  ⟨(.box (-3) 3 4),by decide +kernel⟩

private theorem part4n303 : Verified (leaf row4 321350 533490 908730) (-7) 1 16 :=
  ⟨(.box (-7) 1 16),by decide +kernel⟩

private theorem part4n304 : Verified (leaf row4 321350 533490 908730) (-7) 3 16 :=
  ⟨(.box (-7) 3 16),by decide +kernel⟩

private theorem part4n306 : Verified (leaf row4 321350 533490 908730) (-11) 1 32 :=
  ⟨(.split (.box (-23) 1 64) (.box (-23) 3 64) (.box (-21) 1 64) (.box (-21) 3 64)),by decide +kernel⟩

private theorem part4n307 : Verified (leaf row4 321350 533490 908730) (-11) 3 32 :=
  ⟨(.box (-11) 3 32),by decide +kernel⟩

private theorem part4n308 : Verified (leaf row4 321350 533490 908730) (-9) 1 32 :=
  ⟨(.split (.box (-19) 1 64) (.box (-19) 3 64) (.split (.box (-35) 1 128) (.box (-35) 3 128) (.box (-33) 1 128) (.box (-33) 3 128)) (.box (-17) 3 64)),by decide +kernel⟩

private theorem part4n309 : Verified (leaf row4 321350 533490 908730) (-9) 3 32 :=
  ⟨(.split (.box (-19) 5 64) (.box (-19) 7 64) (.box (-17) 5 64) (.box (-17) 7 64)),by decide +kernel⟩

private theorem part4n305 : Verified (leaf row4 321350 533490 908730) (-5) 1 16 :=
  branch (-5) 1 16 part4n306 part4n307 part4n308 part4n309

private theorem part4n310 : Verified (leaf row4 321350 533490 908730) (-5) 3 16 :=
  ⟨(.box (-5) 3 16),by decide +kernel⟩

private theorem part4n302 : Verified (leaf row4 321350 533490 908730) (-3) 1 8 :=
  branch (-3) 1 8 part4n303 part4n304 part4n305 part4n310

private theorem part4n311 : Verified (leaf row4 321350 533490 908730) (-3) 3 8 :=
  ⟨(.box (-3) 3 8),by decide +kernel⟩

private theorem part4n314 : Verified (leaf row4 321350 533490 908730) (-7) 1 32 :=
  ⟨(.split (.split (.box (-31) 1 128) (.box (-31) 3 128) (.box (-29) 1 128) (.box (-29) 3 128)) (.box (-15) 3 64) (.split (.box (-27) 1 128) (.box (-27) 3 128) (.box (-25) 1 128) (.box (-25) 3 128)) (.split (.box (-27) 5 128) (.box (-27) 7 128) (.box (-25) 5 128) (.box (-25) 7 128))),by decide +kernel⟩

private theorem part4n315 : Verified (leaf row4 321350 533490 908730) (-7) 3 32 :=
  ⟨(.split (.box (-15) 5 64) (.box (-15) 7 64) (.box (-13) 5 64) (.box (-13) 7 64)),by decide +kernel⟩

private theorem part4n317 : Verified (leaf row4 321350 533490 908730) (-11) 1 64 :=
  ⟨(.split (.box (-23) 1 128) (.box (-23) 3 128) (.box (-21) 1 128) (.box (-21) 3 128)),by decide +kernel⟩

private theorem part4n318 : Verified (leaf row4 321350 533490 908730) (-11) 3 64 :=
  ⟨(.split (.box (-23) 5 128) (.box (-23) 7 128) (.box (-21) 5 128) (.box (-21) 7 128)),by decide +kernel⟩

private theorem part4n319 : Verified (leaf row4 321350 533490 908730) (-9) 1 64 :=
  ⟨(.split (.split (.box (-39) 1 256) (.box (-39) 3 256) (.box (-37) 1 256) (.box (-37) 3 256)) (.box (-19) 3 128) (.split (.box (-35) 1 256) (.box (-35) 3 256) (.box (-33) 1 256) (.box (-33) 3 256)) (.box (-17) 3 128)),by decide +kernel⟩

private theorem part4n320 : Verified (leaf row4 321350 533490 908730) (-9) 3 64 :=
  ⟨(.split (.box (-19) 5 128) (.box (-19) 7 128) (.box (-17) 5 128) (.box (-17) 7 128)),by decide +kernel⟩

private theorem part4n316 : Verified (leaf row4 321350 533490 908730) (-5) 1 32 :=
  branch (-5) 1 32 part4n317 part4n318 part4n319 part4n320

private theorem part4n321 : Verified (leaf row4 321350 533490 908730) (-5) 3 32 :=
  ⟨(.split (.box (-11) 5 64) (.box (-11) 7 64) (.split (.box (-19) 9 128) (.box (-19) 11 128) (.box (-17) 9 128) (.box (-17) 11 128)) (.split (.box (-19) 13 128) (.box (-19) 15 128) (.box (-17) 13 128) (.box (-17) 15 128))),by decide +kernel⟩

private theorem part4n313 : Verified (leaf row4 321350 533490 908730) (-3) 1 16 :=
  branch (-3) 1 16 part4n314 part4n315 part4n316 part4n321

private theorem part4n322 : Verified (leaf row4 321350 533490 908730) (-3) 3 16 :=
  ⟨(.split (.split (.box (-15) 9 64) (.box (-15) 11 64) (.box (-13) 9 64) (.box (-13) 11 64)) (.box (-7) 7 32) (.split (.box (-11) 9 64) (.box (-11) 11 64) (.box (-9) 9 64) (.box (-9) 11 64)) (.split (.box (-11) 13 64) (.box (-11) 15 64) (.box (-9) 13 64) (.box (-9) 15 64))),by decide +kernel⟩

private theorem part4n325 : Verified (leaf row4 321350 533490 908730) (-7) 1 64 :=
  ⟨(.split (.split (.box (-31) 1 256) (.box (-31) 3 256) (.box (-29) 1 256) (.box (-29) 3 256)) (.box (-15) 3 128) (.split (.box (-27) 1 256) (.box (-27) 3 256) (.box (-25) 1 256) (.box (-25) 3 256)) (.split (.box (-27) 5 256) (.box (-27) 7 256) (.box (-25) 5 256) (.box (-25) 7 256))),by decide +kernel⟩

private theorem part4n326 : Verified (leaf row4 321350 533490 908730) (-7) 3 64 :=
  ⟨(.split (.box (-15) 5 128) (.box (-15) 7 128) (.box (-13) 5 128) (.box (-13) 7 128)),by decide +kernel⟩

private theorem part4n328 : Verified (leaf row4 321350 533490 908730) (-11) 1 128 :=
  ⟨(.split (.box (-23) 1 256) (.box (-23) 3 256) (.split (.box (-43) 1 512) (.box (-43) 3 512) (.box (-41) 1 512) (.box (-41) 3 512)) (.box (-21) 3 256)),by decide +kernel⟩

private theorem part4n329 : Verified (leaf row4 321350 533490 908730) (-11) 3 128 :=
  ⟨(.split (.box (-23) 5 256) (.box (-23) 7 256) (.box (-21) 5 256) (.box (-21) 7 256)),by decide +kernel⟩

private theorem part4n330 : Verified (leaf row4 321350 533490 908730) (-9) 1 128 :=
  ⟨(.split (.split (.box (-39) 1 512) (.box (-39) 3 512) (.box (-37) 1 512) (.box (-37) 3 512)) (.box (-19) 3 256) (.split (.box (-35) 1 512) (.box (-35) 3 512) (.box (-33) 1 512) (.box (-33) 3 512)) (.box (-17) 3 256)),by decide +kernel⟩

private theorem part4n331 : Verified (leaf row4 321350 533490 908730) (-9) 3 128 :=
  ⟨(.split (.box (-19) 5 256) (.box (-19) 7 256) (.box (-17) 5 256) (.box (-17) 7 256)),by decide +kernel⟩

private theorem part4n327 : Verified (leaf row4 321350 533490 908730) (-5) 1 64 :=
  branch (-5) 1 64 part4n328 part4n329 part4n330 part4n331

private theorem part4n332 : Verified (leaf row4 321350 533490 908730) (-5) 3 64 :=
  ⟨(.split (.box (-11) 5 128) (.box (-11) 7 128) (.split (.box (-19) 9 256) (.box (-19) 11 256) (.box (-17) 9 256) (.box (-17) 11 256)) (.split (.box (-19) 13 256) (.box (-19) 15 256) (.box (-17) 13 256) (.box (-17) 15 256))),by decide +kernel⟩

private theorem part4n324 : Verified (leaf row4 321350 533490 908730) (-3) 1 32 :=
  branch (-3) 1 32 part4n325 part4n326 part4n327 part4n332

private theorem part4n334 : Verified (leaf row4 321350 533490 908730) (-7) 5 64 :=
  ⟨(.split (.box (-15) 9 128) (.box (-15) 11 128) (.box (-13) 9 128) (.box (-13) 11 128)),by decide +kernel⟩

private theorem part4n335 : Verified (leaf row4 321350 533490 908730) (-7) 7 64 :=
  ⟨(.split (.box (-15) 13 128) (.box (-15) 15 128) (.box (-13) 13 128) (.box (-13) 15 128)),by decide +kernel⟩

private theorem part4n336 : Verified (leaf row4 321350 533490 908730) (-5) 5 64 :=
  ⟨(.split (.box (-11) 9 128) (.box (-11) 11 128) (.box (-9) 9 128) (.box (-9) 11 128)),by decide +kernel⟩

private theorem part4n337 : Verified (leaf row4 321350 533490 908730) (-5) 7 64 :=
  ⟨(.split (.box (-11) 13 128) (.box (-11) 15 128) (.box (-9) 13 128) (.box (-9) 15 128)),by decide +kernel⟩

private theorem part4n333 : Verified (leaf row4 321350 533490 908730) (-3) 3 32 :=
  branch (-3) 3 32 part4n334 part4n335 part4n336 part4n337

private theorem part4n340 : Verified (leaf row4 321350 533490 908730) (-7) 1 128 :=
  ⟨(.split (.split (.box (-31) 1 512) (.box (-31) 3 512) (.box (-29) 1 512) (.box (-29) 3 512)) (.box (-15) 3 256) (.split (.box (-27) 1 512) (.box (-27) 3 512) (.box (-25) 1 512) (.box (-25) 3 512)) (.split (.box (-27) 5 512) (.box (-27) 7 512) (.box (-25) 5 512) (.box (-25) 7 512))),by decide +kernel⟩

private theorem part4n341 : Verified (leaf row4 321350 533490 908730) (-7) 3 128 :=
  ⟨(.split (.box (-15) 5 256) (.box (-15) 7 256) (.box (-13) 5 256) (.box (-13) 7 256)),by decide +kernel⟩

private theorem part4n343 : Verified (leaf row4 321350 533490 908730) (-11) 1 256 :=
  ⟨(.split (.split (.box (-47) 1 1024) (.box (-47) 3 1024) (.box (-45) 1 1024) (.box (-45) 3 1024)) (.box (-23) 3 512) (.split (.box (-43) 1 1024) (.box (-43) 3 1024) (.box (-41) 1 1024) (.box (-41) 3 1024)) (.box (-21) 3 512)),by decide +kernel⟩

private theorem part4n344 : Verified (leaf row4 321350 533490 908730) (-11) 3 256 :=
  ⟨(.split (.box (-23) 5 512) (.box (-23) 7 512) (.box (-21) 5 512) (.box (-21) 7 512)),by decide +kernel⟩

private theorem part4n345 : Verified (leaf row4 321350 533490 908730) (-9) 1 256 :=
  ⟨(.split (.split (.box (-39) 1 1024) (.box (-39) 3 1024) (.box (-37) 1 1024) (.box (-37) 3 1024)) (.box (-19) 3 512) (.split (.box (-35) 1 1024) (.box (-35) 3 1024) (.box (-33) 1 1024) (.box (-33) 3 1024)) (.box (-17) 3 512)),by decide +kernel⟩

private theorem part4n346 : Verified (leaf row4 321350 533490 908730) (-9) 3 256 :=
  ⟨(.split (.box (-19) 5 512) (.box (-19) 7 512) (.box (-17) 5 512) (.box (-17) 7 512)),by decide +kernel⟩

private theorem part4n342 : Verified (leaf row4 321350 533490 908730) (-5) 1 128 :=
  branch (-5) 1 128 part4n343 part4n344 part4n345 part4n346

private theorem part4n347 : Verified (leaf row4 321350 533490 908730) (-5) 3 128 :=
  ⟨(.split (.split (.box (-23) 9 512) (.box (-23) 11 512) (.box (-21) 9 512) (.box (-21) 11 512)) (.box (-11) 7 256) (.split (.box (-19) 9 512) (.box (-19) 11 512) (.box (-17) 9 512) (.box (-17) 11 512)) (.split (.box (-19) 13 512) (.box (-19) 15 512) (.box (-17) 13 512) (.box (-17) 15 512))),by decide +kernel⟩

private theorem part4n339 : Verified (leaf row4 321350 533490 908730) (-3) 1 64 :=
  branch (-3) 1 64 part4n340 part4n341 part4n342 part4n347

private theorem part4n349 : Verified (leaf row4 321350 533490 908730) (-7) 5 128 :=
  ⟨(.split (.box (-15) 9 256) (.box (-15) 11 256) (.box (-13) 9 256) (.box (-13) 11 256)),by decide +kernel⟩

private theorem part4n350 : Verified (leaf row4 321350 533490 908730) (-7) 7 128 :=
  ⟨(.split (.box (-15) 13 256) (.box (-15) 15 256) (.box (-13) 13 256) (.box (-13) 15 256)),by decide +kernel⟩

private theorem part4n351 : Verified (leaf row4 321350 533490 908730) (-5) 5 128 :=
  ⟨(.split (.box (-11) 9 256) (.box (-11) 11 256) (.box (-9) 9 256) (.box (-9) 11 256)),by decide +kernel⟩

private theorem part4n352 : Verified (leaf row4 321350 533490 908730) (-5) 7 128 :=
  ⟨(.split (.box (-11) 13 256) (.box (-11) 15 256) (.box (-9) 13 256) (.box (-9) 15 256)),by decide +kernel⟩

private theorem part4n348 : Verified (leaf row4 321350 533490 908730) (-3) 3 64 :=
  branch (-3) 3 64 part4n349 part4n350 part4n351 part4n352

private theorem part4n356 : Verified (leaf row4 321350 533490 908730) (-15) 1 512 :=
  ⟨(.split (.box (-31) 1 1024) (.box (-31) 3 1024) (.box (-29) 1 1024) (.box (-29) 3 1024)),by decide +kernel⟩

private theorem part4n357 : Verified (leaf row4 321350 533490 908730) (-15) 3 512 :=
  ⟨(.split (.box (-31) 5 1024) (.box (-31) 7 1024) (.box (-29) 5 1024) (.box (-29) 7 1024)),by decide +kernel⟩

private theorem part4n358 : Verified (leaf row4 321350 533490 908730) (-13) 1 512 :=
  ⟨(.split (.box (-27) 1 1024) (.box (-27) 3 1024) (.box (-25) 1 1024) (.box (-25) 3 1024)),by decide +kernel⟩

private theorem part4n359 : Verified (leaf row4 321350 533490 908730) (-13) 3 512 :=
  ⟨(.split (.box (-27) 5 1024) (.box (-27) 7 1024) (.box (-25) 5 1024) (.box (-25) 7 1024)),by decide +kernel⟩

private theorem part4n355 : Verified (leaf row4 321350 533490 908730) (-7) 1 256 :=
  branch (-7) 1 256 part4n356 part4n357 part4n358 part4n359

private theorem part4n360 : Verified (leaf row4 321350 533490 908730) (-7) 3 256 :=
  ⟨(.split (.box (-15) 5 512) (.box (-15) 7 512) (.split (.box (-27) 9 1024) (.box (-27) 11 1024) (.box (-25) 9 1024) (.box (-25) 11 1024)) (.box (-13) 7 512)),by decide +kernel⟩

private theorem part4n362 : Verified (leaf row4 321350 533490 908730) (-11) 1 512 :=
  ⟨(.split (.box (-23) 1 1024) (.box (-23) 3 1024) (.box (-21) 1 1024) (.split (.box (-43) 5 2048) (.box (-43) 7 2048) (.box (-41) 5 2048) (.box (-41) 7 2048))),by decide +kernel⟩

private theorem part4n363 : Verified (leaf row4 321350 533490 908730) (-11) 3 512 :=
  ⟨(.split (.box (-23) 5 1024) (.box (-23) 7 1024) (.split (.box (-43) 9 2048) (.box (-43) 11 2048) (.box (-41) 9 2048) (.box (-41) 11 2048)) (.box (-21) 7 1024)),by decide +kernel⟩

private theorem part4n365 : Verified (leaf row4 321350 533490 908730) (-19) 1 1024 :=
  ⟨(.split (.box (-39) 1 2048) (.box (-39) 3 2048) (.box (-37) 1 2048) (.box (-37) 3 2048)),by decide +kernel⟩

private theorem part4n366 : Verified (leaf row4 321350 533490 908730) (-19) 3 1024 :=
  ⟨(.split (.box (-39) 5 2048) (.box (-39) 7 2048) (.box (-37) 5 2048) (.split (.box (-75) 13 4096) (.box (-75) 15 4096) (.box (-73) 13 4096) (.box (-73) 15 4096))),by decide +kernel⟩

private theorem part4n367 : Verified (leaf row4 321350 533490 908730) (-17) 1 1024 :=
  ⟨(.split (.box (-35) 1 2048) (.box (-35) 3 2048) (.box (-33) 1 2048) (.box (-33) 3 2048)),by decide +kernel⟩

private theorem part4n369 : Verified (leaf row4 321350 533490 908730) (-35) 5 2048 :=
  ⟨(.split (.box (-71) 9 4096) (.box (-71) 11 4096) (.box (-69) 9 4096) (.box (-69) 11 4096)),by decide +kernel⟩

private theorem part4n371 : Verified (leaf row4 321350 533490 908730) (-71) 13 4096 :=
  ⟨(.split (.box (-143) 25 8192) (.box (-143) 27 8192) (.box (-141) 25 8192) (.box (-141) 27 8192)),by decide +kernel⟩

private theorem part4n372 : Verified (leaf row4 321350 533490 908730) (-71) 15 4096 :=
  ⟨(.split (.box (-143) 29 8192) (.box (-143) 31 8192) (.box (-141) 29 8192) (.box (-141) 31 8192)),by decide +kernel⟩

private theorem part4n373 : Verified (leaf row4 321350 533490 908730) (-69) 13 4096 :=
  ⟨(.split (.box (-139) 25 8192) (.box (-139) 27 8192) (.box (-137) 25 8192) (.split (.box (-275) 53 16384) (.box (-275) 55 16384) (.box (-273) 53 16384) (.box (-273) 55 16384))),by decide +kernel⟩

private theorem part4n375 : Verified (leaf row4 321350 533490 908730) (-139) 29 8192 :=
  ⟨(.split (.box (-279) 57 16384) (.box (-279) 59 16384) (.box (-277) 57 16384) (.box (-277) 59 16384)),by decide +kernel⟩

private theorem part4n376 : Verified (leaf row4 321350 533490 908730) (-139) 31 8192 :=
  ⟨(.split (.box (-279) 61 16384) (.box (-279) 63 16384) (.box (-277) 61 16384) (.box (-277) 63 16384)),by decide +kernel⟩

private theorem part4n378 : Verified (leaf row4 321350 533490 908730) (-275) 57 16384 :=
  ⟨(.split (.box (-551) 113 32768) (.box (-551) 115 32768) (.box (-549) 113 32768) (.box (-549) 115 32768)),by decide +kernel⟩

private theorem part4n379 : Verified (leaf row4 321350 533490 908730) (-275) 59 16384 :=
  ⟨(.split (.box (-551) 117 32768) (.box (-551) 119 32768) (.box (-549) 117 32768) (.box (-549) 119 32768)),by decide +kernel⟩

private theorem part4n380 : Verified (leaf row4 321350 533490 908730) (-273) 57 16384 :=
  ⟨(.split (.box (-547) 113 32768) (.box (-547) 115 32768) (.box (-545) 113 32768) (.box (-545) 115 32768)),by decide +kernel⟩

private theorem part4n381 : Verified (leaf row4 321350 533490 908730) (-273) 59 16384 :=
  ⟨(.split (.box (-547) 117 32768) (.box (-547) 119 32768) (.box (-545) 117 32768) (.box (-545) 119 32768)),by decide +kernel⟩

private theorem part4n377 : Verified (leaf row4 321350 533490 908730) (-137) 29 8192 :=
  branch (-137) 29 8192 part4n378 part4n379 part4n380 part4n381

private theorem part4n382 : Verified (leaf row4 321350 533490 908730) (-137) 31 8192 :=
  ⟨(.split (.box (-275) 61 16384) (.box (-275) 63 16384) (.box (-273) 61 16384) (.box (-273) 63 16384)),by decide +kernel⟩

private theorem part4n374 : Verified (leaf row4 321350 533490 908730) (-69) 15 4096 :=
  branch (-69) 15 4096 part4n375 part4n376 part4n377 part4n382

private theorem part4n370 : Verified (leaf row4 321350 533490 908730) (-35) 7 2048 :=
  branch (-35) 7 2048 part4n371 part4n372 part4n373 part4n374

private theorem part4n383 : Verified (leaf row4 321350 533490 908730) (-33) 5 2048 :=
  ⟨(.split (.box (-67) 9 4096) (.box (-67) 11 4096) (.box (-65) 9 4096) (.box (-65) 11 4096)),by decide +kernel⟩

private theorem part4n385 : Verified (leaf row4 321350 533490 908730) (-67) 13 4096 :=
  ⟨(.split (.box (-135) 25 8192) (.split (.box (-271) 53 16384) (.box (-271) 55 16384) (.box (-269) 53 16384) (.box (-269) 55 16384)) (.box (-133) 25 8192) (.box (-133) 27 8192)),by decide +kernel⟩

private theorem part4n387 : Verified (leaf row4 321350 533490 908730) (-135) 29 8192 :=
  ⟨(.split (.split (.box (-543) 113 32768) (.box (-543) 115 32768) (.box (-541) 113 32768) (.box (-541) 115 32768)) (.split (.box (-543) 117 32768) (.box (-543) 119 32768) (.box (-541) 117 32768) (.box (-541) 119 32768)) (.box (-269) 57 16384) (.split (.box (-539) 117 32768) (.box (-539) 119 32768) (.box (-537) 117 32768) (.box (-537) 119 32768))),by decide +kernel⟩

private theorem part4n388 : Verified (leaf row4 321350 533490 908730) (-135) 31 8192 :=
  ⟨(.split (.box (-271) 61 16384) (.box (-271) 63 16384) (.box (-269) 61 16384) (.box (-269) 63 16384)),by decide +kernel⟩

private theorem part4n389 : Verified (leaf row4 321350 533490 908730) (-133) 29 8192 :=
  ⟨(.box (-133) 29 8192),by decide +kernel⟩

private theorem part4n390 : Verified (leaf row4 321350 533490 908730) (-133) 31 8192 :=
  ⟨(.split (.box (-267) 61 16384) (.box (-267) 63 16384) (.box (-265) 61 16384) (.box (-265) 63 16384)),by decide +kernel⟩

private theorem part4n386 : Verified (leaf row4 321350 533490 908730) (-67) 15 4096 :=
  branch (-67) 15 4096 part4n387 part4n388 part4n389 part4n390

private theorem part4n391 : Verified (leaf row4 321350 533490 908730) (-65) 13 4096 :=
  ⟨(.split (.box (-131) 25 8192) (.box (-131) 27 8192) (.box (-129) 25 8192) (.box (-129) 27 8192)),by decide +kernel⟩

private theorem part4n392 : Verified (leaf row4 321350 533490 908730) (-65) 15 4096 :=
  ⟨(.split (.box (-131) 29 8192) (.box (-131) 31 8192) (.box (-129) 29 8192) (.box (-129) 31 8192)),by decide +kernel⟩

private theorem part4n384 : Verified (leaf row4 321350 533490 908730) (-33) 7 2048 :=
  branch (-33) 7 2048 part4n385 part4n386 part4n391 part4n392

private theorem part4n368 : Verified (leaf row4 321350 533490 908730) (-17) 3 1024 :=
  branch (-17) 3 1024 part4n369 part4n370 part4n383 part4n384

private theorem part4n364 : Verified (leaf row4 321350 533490 908730) (-9) 1 512 :=
  branch (-9) 1 512 part4n365 part4n366 part4n367 part4n368

private theorem part4n394 : Verified (leaf row4 321350 533490 908730) (-19) 5 1024 :=
  ⟨(.split (.box (-39) 9 2048) (.box (-39) 11 2048) (.split (.box (-75) 17 4096) (.box (-75) 19 4096) (.box (-73) 17 4096) (.box (-73) 19 4096)) (.box (-37) 11 2048)),by decide +kernel⟩

private theorem part4n395 : Verified (leaf row4 321350 533490 908730) (-19) 7 1024 :=
  ⟨(.split (.box (-39) 13 2048) (.box (-39) 15 2048) (.box (-37) 13 2048) (.box (-37) 15 2048)),by decide +kernel⟩

private theorem part4n397 : Verified (leaf row4 321350 533490 908730) (-35) 9 2048 :=
  ⟨(.split (.split (.box (-143) 33 8192) (.box (-143) 35 8192) (.box (-141) 33 8192) (.box (-141) 35 8192)) (.box (-71) 19 4096) (.split (.box (-139) 33 8192) (.box (-139) 35 8192) (.box (-137) 33 8192) (.box (-137) 35 8192)) (.box (-69) 19 4096)),by decide +kernel⟩

private theorem part4n398 : Verified (leaf row4 321350 533490 908730) (-35) 11 2048 :=
  ⟨(.box (-35) 11 2048),by decide +kernel⟩

private theorem part4n399 : Verified (leaf row4 321350 533490 908730) (-33) 9 2048 :=
  ⟨(.split (.split (.box (-135) 33 8192) (.box (-135) 35 8192) (.box (-133) 33 8192) (.box (-133) 35 8192)) (.box (-67) 19 4096) (.box (-65) 17 4096) (.box (-65) 19 4096)),by decide +kernel⟩

private theorem part4n400 : Verified (leaf row4 321350 533490 908730) (-33) 11 2048 :=
  ⟨(.box (-33) 11 2048),by decide +kernel⟩

private theorem part4n396 : Verified (leaf row4 321350 533490 908730) (-17) 5 1024 :=
  branch (-17) 5 1024 part4n397 part4n398 part4n399 part4n400

private theorem part4n401 : Verified (leaf row4 321350 533490 908730) (-17) 7 1024 :=
  ⟨(.split (.box (-35) 13 2048) (.box (-35) 15 2048) (.box (-33) 13 2048) (.box (-33) 15 2048)),by decide +kernel⟩

private theorem part4n393 : Verified (leaf row4 321350 533490 908730) (-9) 3 512 :=
  branch (-9) 3 512 part4n394 part4n395 part4n396 part4n401

private theorem part4n361 : Verified (leaf row4 321350 533490 908730) (-5) 1 256 :=
  branch (-5) 1 256 part4n362 part4n363 part4n364 part4n393

private theorem part4n402 : Verified (leaf row4 321350 533490 908730) (-5) 3 256 :=
  ⟨(.split (.split (.box (-23) 9 1024) (.box (-23) 11 1024) (.box (-21) 9 1024) (.box (-21) 11 1024)) (.split (.box (-23) 13 1024) (.box (-23) 15 1024) (.box (-21) 13 1024) (.box (-21) 15 1024)) (.split (.box (-19) 9 1024) (.box (-19) 11 1024) (.box (-17) 9 1024) (.box (-17) 11 1024)) (.box (-9) 7 512)),by decide +kernel⟩

private theorem part4n354 : Verified (leaf row4 321350 533490 908730) (-3) 1 128 :=
  branch (-3) 1 128 part4n355 part4n360 part4n361 part4n402

private theorem part4n404 : Verified (leaf row4 321350 533490 908730) (-7) 5 256 :=
  ⟨(.split (.box (-15) 9 512) (.box (-15) 11 512) (.box (-13) 9 512) (.box (-13) 11 512)),by decide +kernel⟩

private theorem part4n405 : Verified (leaf row4 321350 533490 908730) (-7) 7 256 :=
  ⟨(.split (.box (-15) 13 512) (.box (-15) 15 512) (.box (-13) 13 512) (.box (-13) 15 512)),by decide +kernel⟩

private theorem part4n406 : Verified (leaf row4 321350 533490 908730) (-5) 5 256 :=
  ⟨(.split (.box (-11) 9 512) (.box (-11) 11 512) (.box (-9) 9 512) (.box (-9) 11 512)),by decide +kernel⟩

private theorem part4n407 : Verified (leaf row4 321350 533490 908730) (-5) 7 256 :=
  ⟨(.split (.box (-11) 13 512) (.box (-11) 15 512) (.box (-9) 13 512) (.box (-9) 15 512)),by decide +kernel⟩

private theorem part4n403 : Verified (leaf row4 321350 533490 908730) (-3) 3 128 :=
  branch (-3) 3 128 part4n404 part4n405 part4n406 part4n407

private theorem part4n410 : Verified (leaf row4 321350 533490 908730) (-7) 1 512 :=
  ⟨(.split (.box (-15) 1 1024) (.split (.box (-31) 5 2048) (.split (.box (-63) 13 4096) (.box (-63) 15 4096) (.box (-61) 13 4096) (.box (-61) 15 4096)) (.box (-29) 5 2048) (.box (-29) 7 2048)) (.box (-13) 1 1024) (.box (-13) 3 1024)),by decide +kernel⟩

private theorem part4n411 : Verified (leaf row4 321350 533490 908730) (-7) 3 512 :=
  ⟨(.split (.split (.split (.box (-63) 17 4096) (.box (-63) 19 4096) (.box (-61) 17 4096) (.box (-61) 19 4096)) (.box (-31) 11 2048) (.box (-29) 9 2048) (.box (-29) 11 2048)) (.box (-15) 7 1024) (.box (-13) 5 1024) (.box (-13) 7 1024)),by decide +kernel⟩

private theorem part4n412 : Verified (leaf row4 321350 533490 908730) (-5) 1 512 :=
  ⟨(.split (.box (-11) 1 1024) (.box (-11) 3 1024) (.box (-9) 1 1024) (.box (-9) 3 1024)),by decide +kernel⟩

private theorem part4n413 : Verified (leaf row4 321350 533490 908730) (-5) 3 512 :=
  ⟨(.split (.box (-11) 5 1024) (.box (-11) 7 1024) (.box (-9) 5 1024) (.box (-9) 7 1024)),by decide +kernel⟩

private theorem part4n409 : Verified (leaf row4 321350 533490 908730) (-3) 1 256 :=
  branch (-3) 1 256 part4n410 part4n411 part4n412 part4n413

private theorem part4n414 : Verified (leaf row4 321350 533490 908730) (-3) 3 256 :=
  ⟨(.split (.split (.box (-15) 9 1024) (.box (-15) 11 1024) (.box (-13) 9 1024) (.box (-13) 11 1024)) (.box (-7) 7 512) (.split (.box (-11) 9 1024) (.box (-11) 11 1024) (.box (-9) 9 1024) (.box (-9) 11 1024)) (.box (-5) 7 512)),by decide +kernel⟩

private theorem part4n416 : Verified (leaf row4 321350 533490 908730) (-3) 1 512 :=
  ⟨(.split (.box (-7) 1 1024) (.box (-7) 3 1024) (.box (-5) 1 1024) (.box (-5) 3 1024)),by decide +kernel⟩

private theorem part4n417 : Verified (leaf row4 321350 533490 908730) (-3) 3 512 :=
  ⟨(.split (.box (-7) 5 1024) (.box (-7) 7 1024) (.box (-5) 5 1024) (.box (-5) 7 1024)),by decide +kernel⟩

private theorem part4n419 : Verified (leaf row4 321350 533490 908730) (-3) 1 1024 :=
  ⟨(.split (.box (-7) 1 2048) (.box (-7) 3 2048) (.split (.box (-11) 1 4096) (.box (-11) 3 4096) (.box (-9) 1 4096) (.box (-9) 3 4096)) (.box (-5) 3 2048)),by decide +kernel⟩

private theorem part4n420 : Verified (leaf row4 321350 533490 908730) (-3) 3 1024 :=
  ⟨(.split (.box (-7) 5 2048) (.box (-7) 7 2048) (.box (-5) 5 2048) (.box (-5) 7 2048)),by decide +kernel⟩

private theorem part4n423 : Verified (leaf row4 321350 533490 908730) (-7) 1 4096 :=
  ⟨(.split (.box (-15) 1 8192) (.box (-15) 3 8192) (.split (.box (-27) 1 16384) (.box (-27) 3 16384) (.box (-25) 1 16384) (.box (-25) 3 16384)) (.box (-13) 3 8192)),by decide +kernel⟩

private theorem part4n424 : Verified (leaf row4 321350 533490 908730) (-7) 3 4096 :=
  ⟨(.split (.box (-15) 5 8192) (.box (-15) 7 8192) (.box (-13) 5 8192) (.box (-13) 7 8192)),by decide +kernel⟩

private theorem part4n426 : Verified (leaf row4 321350 533490 908730) (-11) 1 8192 :=
  ⟨(.split (.split (.box (-47) 1 32768) (.box (-47) 3 32768) (.box (-45) 1 32768) (.box (-45) 3 32768)) (.box (-23) 3 16384) (.box (-21) 1 16384) (.box (-21) 3 16384)),by decide +kernel⟩

private theorem part4n427 : Verified (leaf row4 321350 533490 908730) (-11) 3 8192 :=
  ⟨(.split (.box (-23) 5 16384) (.box (-23) 7 16384) (.box (-21) 5 16384) (.box (-21) 7 16384)),by decide +kernel⟩

private theorem part4n428 : Verified (leaf row4 321350 533490 908730) (-9) 1 8192 :=
  ⟨(.split (.box (-19) 1 16384) (.box (-19) 3 16384) (.box (-17) 1 16384) (.box (-17) 3 16384)),by decide +kernel⟩

private theorem part4n429 : Verified (leaf row4 321350 533490 908730) (-9) 3 8192 :=
  ⟨(.split (.box (-19) 5 16384) (.box (-19) 7 16384) (.box (-17) 5 16384) (.box (-17) 7 16384)),by decide +kernel⟩

private theorem part4n425 : Verified (leaf row4 321350 533490 908730) (-5) 1 4096 :=
  branch (-5) 1 4096 part4n426 part4n427 part4n428 part4n429

private theorem part4n430 : Verified (leaf row4 321350 533490 908730) (-5) 3 4096 :=
  ⟨(.split (.split (.box (-23) 9 16384) (.box (-23) 11 16384) (.box (-21) 9 16384) (.box (-21) 11 16384)) (.box (-11) 7 8192) (.split (.box (-19) 9 16384) (.box (-19) 11 16384) (.box (-17) 9 16384) (.box (-17) 11 16384)) (.split (.box (-19) 13 16384) (.box (-19) 15 16384) (.box (-17) 13 16384) (.box (-17) 15 16384))),by decide +kernel⟩

private theorem part4n422 : Verified (leaf row4 321350 533490 908730) (-3) 1 2048 :=
  branch (-3) 1 2048 part4n423 part4n424 part4n425 part4n430

private theorem part4n431 : Verified (leaf row4 321350 533490 908730) (-3) 3 2048 :=
  ⟨(.split (.box (-7) 5 4096) (.box (-7) 7 4096) (.split (.box (-11) 9 8192) (.box (-11) 11 8192) (.split (.box (-19) 17 16384) (.box (-19) 19 16384) (.box (-17) 17 16384) (.box (-17) 19 16384)) (.box (-9) 11 8192)) (.split (.box (-11) 13 8192) (.box (-11) 15 8192) (.box (-9) 13 8192) (.box (-9) 15 8192))),by decide +kernel⟩

private theorem part4n433 : Verified (leaf row4 321350 533490 908730) (-3) 1 4096 :=
  ⟨(.split (.split (.box (-15) 1 16384) (.box (-15) 3 16384) (.box (-13) 1 16384) (.box (-13) 3 16384)) (.split (.box (-15) 5 16384) (.box (-15) 7 16384) (.box (-13) 5 16384) (.box (-13) 7 16384)) (.box (-5) 1 8192) (.box (-5) 3 8192)),by decide +kernel⟩

private theorem part4n435 : Verified (leaf row4 321350 533490 908730) (-7) 5 8192 :=
  ⟨(.split (.box (-15) 9 16384) (.box (-15) 11 16384) (.box (-13) 9 16384) (.box (-13) 11 16384)),by decide +kernel⟩

private theorem part4n436 : Verified (leaf row4 321350 533490 908730) (-7) 7 8192 :=
  ⟨(.split (.box (-15) 13 16384) (.box (-15) 15 16384) (.box (-13) 13 16384) (.box (-13) 15 16384)),by decide +kernel⟩

private theorem part4n437 : Verified (leaf row4 321350 533490 908730) (-5) 5 8192 :=
  ⟨(.split (.box (-11) 9 16384) (.box (-11) 11 16384) (.box (-9) 9 16384) (.box (-9) 11 16384)),by decide +kernel⟩

private theorem part4n438 : Verified (leaf row4 321350 533490 908730) (-5) 7 8192 :=
  ⟨(.split (.box (-11) 13 16384) (.box (-11) 15 16384) (.box (-9) 13 16384) (.box (-9) 15 16384)),by decide +kernel⟩

private theorem part4n434 : Verified (leaf row4 321350 533490 908730) (-3) 3 4096 :=
  branch (-3) 3 4096 part4n435 part4n436 part4n437 part4n438

private theorem part4n439 : Verified (leaf row4 321350 533490 908730) (-1) 1 4096 :=
  ⟨(.box (-1) 1 4096),by decide +kernel⟩

private theorem part4n440 : Verified (leaf row4 321350 533490 908730) (-1) 3 4096 :=
  ⟨(.split (.box (-3) 5 8192) (.box (-3) 7 8192) (.box (-1) 5 8192) (.box (-1) 7 8192)),by decide +kernel⟩

private theorem part4n432 : Verified (leaf row4 321350 533490 908730) (-1) 1 2048 :=
  branch (-1) 1 2048 part4n433 part4n434 part4n439 part4n440

private theorem part4n443 : Verified (leaf row4 321350 533490 908730) (-7) 9 8192 :=
  ⟨(.split (.box (-15) 17 16384) (.box (-15) 19 16384) (.box (-13) 17 16384) (.box (-13) 19 16384)),by decide +kernel⟩

private theorem part4n444 : Verified (leaf row4 321350 533490 908730) (-7) 11 8192 :=
  ⟨(.split (.box (-15) 21 16384) (.box (-15) 23 16384) (.box (-13) 21 16384) (.box (-13) 23 16384)),by decide +kernel⟩

private theorem part4n445 : Verified (leaf row4 321350 533490 908730) (-5) 9 8192 :=
  ⟨(.split (.box (-11) 17 16384) (.box (-11) 19 16384) (.box (-9) 17 16384) (.box (-9) 19 16384)),by decide +kernel⟩

private theorem part4n446 : Verified (leaf row4 321350 533490 908730) (-5) 11 8192 :=
  ⟨(.split (.box (-11) 21 16384) (.box (-11) 23 16384) (.box (-9) 21 16384) (.box (-9) 23 16384)),by decide +kernel⟩

private theorem part4n442 : Verified (leaf row4 321350 533490 908730) (-3) 5 4096 :=
  branch (-3) 5 4096 part4n443 part4n444 part4n445 part4n446

private theorem part4n448 : Verified (leaf row4 321350 533490 908730) (-7) 13 8192 :=
  ⟨(.split (.box (-15) 25 16384) (.box (-15) 27 16384) (.box (-13) 25 16384) (.box (-13) 27 16384)),by decide +kernel⟩

private theorem part4n449 : Verified (leaf row4 321350 533490 908730) (-7) 15 8192 :=
  ⟨(.box (-7) 15 8192),by decide +kernel⟩

private theorem part4n450 : Verified (leaf row4 321350 533490 908730) (-5) 13 8192 :=
  ⟨(.split (.box (-11) 25 16384) (.box (-11) 27 16384) (.box (-9) 25 16384) (.split (.box (-19) 53 32768) (.box (-19) 55 32768) (.box (-17) 53 32768) (.box (-17) 55 32768))),by decide +kernel⟩

private theorem part4n451 : Verified (leaf row4 321350 533490 908730) (-5) 15 8192 :=
  ⟨(.split (.box (-11) 29 16384) (.box (-11) 31 16384) (.split (.box (-19) 57 32768) (.box (-19) 59 32768) (.box (-17) 57 32768) (.box (-17) 59 32768)) (.box (-9) 31 16384)),by decide +kernel⟩

private theorem part4n447 : Verified (leaf row4 321350 533490 908730) (-3) 7 4096 :=
  branch (-3) 7 4096 part4n448 part4n449 part4n450 part4n451

private theorem part4n452 : Verified (leaf row4 321350 533490 908730) (-1) 5 4096 :=
  ⟨(.split (.split (.box (-7) 17 16384) (.box (-7) 19 16384) (.box (-5) 17 16384) (.box (-5) 19 16384)) (.split (.box (-7) 21 16384) (.box (-7) 23 16384) (.box (-5) 21 16384) (.box (-5) 23 16384)) (.box (-1) 9 8192) (.box (-1) 11 8192)),by decide +kernel⟩

private theorem part4n454 : Verified (leaf row4 321350 533490 908730) (-3) 13 8192 :=
  ⟨(.split (.split (.box (-15) 49 32768) (.box (-15) 51 32768) (.box (-13) 49 32768) (.box (-13) 51 32768)) (.split (.box (-15) 53 32768) (.box (-15) 55 32768) (.box (-13) 53 32768) (.box (-13) 55 32768)) (.box (-5) 25 16384) (.box (-5) 27 16384)),by decide +kernel⟩

private theorem part4n455 : Verified (leaf row4 321350 533490 908730) (-3) 15 8192 :=
  ⟨(.split (.box (-7) 29 16384) (.split (.box (-15) 61 32768) (.box (-15) 63 32768) (.box (-13) 61 32768) (.box (-13) 63 32768)) (.split (.box (-11) 57 32768) (.box (-11) 59 32768) (.box (-9) 57 32768) (.box (-9) 59 32768)) (.split (.box (-11) 61 32768) (.box (-11) 63 32768) (.box (-9) 61 32768) (.box (-9) 63 32768))),by decide +kernel⟩

private theorem part4n456 : Verified (leaf row4 321350 533490 908730) (-1) 13 8192 :=
  ⟨(.box (-1) 13 8192),by decide +kernel⟩

private theorem part4n457 : Verified (leaf row4 321350 533490 908730) (-1) 15 8192 :=
  ⟨(.split (.box (-3) 29 16384) (.box (-3) 31 16384) (.box (-1) 29 16384) (.box (-1) 31 16384)),by decide +kernel⟩

private theorem part4n453 : Verified (leaf row4 321350 533490 908730) (-1) 7 4096 :=
  branch (-1) 7 4096 part4n454 part4n455 part4n456 part4n457

private theorem part4n441 : Verified (leaf row4 321350 533490 908730) (-1) 3 2048 :=
  branch (-1) 3 2048 part4n442 part4n447 part4n452 part4n453

private theorem part4n421 : Verified (leaf row4 321350 533490 908730) (-1) 1 1024 :=
  branch (-1) 1 1024 part4n422 part4n431 part4n432 part4n441

private theorem part4n459 : Verified (leaf row4 321350 533490 908730) (-3) 5 2048 :=
  ⟨(.split (.box (-7) 9 4096) (.box (-7) 11 4096) (.box (-5) 9 4096) (.box (-5) 11 4096)),by decide +kernel⟩

private theorem part4n460 : Verified (leaf row4 321350 533490 908730) (-3) 7 2048 :=
  ⟨(.split (.box (-7) 13 4096) (.box (-7) 15 4096) (.box (-5) 13 4096) (.box (-5) 15 4096)),by decide +kernel⟩

private theorem part4n462 : Verified (leaf row4 321350 533490 908730) (-3) 9 4096 :=
  ⟨(.split (.box (-7) 17 8192) (.box (-7) 19 8192) (.split (.box (-11) 33 16384) (.box (-11) 35 16384) (.box (-9) 33 16384) (.box (-9) 35 16384)) (.box (-5) 19 8192)),by decide +kernel⟩

private theorem part4n463 : Verified (leaf row4 321350 533490 908730) (-3) 11 4096 :=
  ⟨(.split (.box (-7) 21 8192) (.box (-7) 23 8192) (.box (-5) 21 8192) (.box (-5) 23 8192)),by decide +kernel⟩

private theorem part4n466 : Verified (leaf row4 321350 533490 908730) (-7) 33 16384 :=
  ⟨(.split (.box (-15) 65 32768) (.box (-15) 67 32768) (.box (-13) 65 32768) (.box (-13) 67 32768)),by decide +kernel⟩

private theorem part4n467 : Verified (leaf row4 321350 533490 908730) (-7) 35 16384 :=
  ⟨(.split (.box (-15) 69 32768) (.box (-15) 71 32768) (.box (-13) 69 32768) (.box (-13) 71 32768)),by decide +kernel⟩

private theorem part4n468 : Verified (leaf row4 321350 533490 908730) (-5) 33 16384 :=
  ⟨(.split (.box (-11) 65 32768) (.box (-11) 67 32768) (.box (-9) 65 32768) (.box (-9) 67 32768)),by decide +kernel⟩

private theorem part4n469 : Verified (leaf row4 321350 533490 908730) (-5) 35 16384 :=
  ⟨(.split (.box (-11) 69 32768) (.box (-11) 71 32768) (.box (-9) 69 32768) (.box (-9) 71 32768)),by decide +kernel⟩

private theorem part4n465 : Verified (leaf row4 321350 533490 908730) (-3) 17 8192 :=
  branch (-3) 17 8192 part4n466 part4n467 part4n468 part4n469

private theorem part4n470 : Verified (leaf row4 321350 533490 908730) (-3) 19 8192 :=
  ⟨(.split (.box (-7) 37 16384) (.box (-7) 39 16384) (.split (.box (-11) 73 32768) (.box (-11) 75 32768) (.box (-9) 73 32768) (.box (-9) 75 32768)) (.split (.box (-11) 77 32768) (.box (-11) 79 32768) (.box (-9) 77 32768) (.box (-9) 79 32768))),by decide +kernel⟩

private theorem part4n471 : Verified (leaf row4 321350 533490 908730) (-1) 17 8192 :=
  ⟨(.split (.split (.box (-7) 65 32768) (.box (-7) 67 32768) (.box (-5) 65 32768) (.box (-5) 67 32768)) (.split (.box (-7) 69 32768) (.box (-7) 71 32768) (.box (-5) 69 32768) (.box (-5) 71 32768)) (.box (-1) 33 16384) (.box (-1) 35 16384)),by decide +kernel⟩

private theorem part4n472 : Verified (leaf row4 321350 533490 908730) (-1) 19 8192 :=
  ⟨(.split (.split (.box (-7) 73 32768) (.box (-7) 75 32768) (.box (-5) 73 32768) (.box (-5) 75 32768)) (.box (-3) 39 16384) (.box (-1) 37 16384) (.box (-1) 39 16384)),by decide +kernel⟩

private theorem part4n464 : Verified (leaf row4 321350 533490 908730) (-1) 9 4096 :=
  branch (-1) 9 4096 part4n465 part4n470 part4n471 part4n472

private theorem part4n474 : Verified (leaf row4 321350 533490 908730) (-3) 21 8192 :=
  ⟨(.split (.box (-7) 41 16384) (.box (-7) 43 16384) (.box (-5) 41 16384) (.box (-5) 43 16384)),by decide +kernel⟩

private theorem part4n475 : Verified (leaf row4 321350 533490 908730) (-3) 23 8192 :=
  ⟨(.split (.box (-7) 45 16384) (.box (-7) 47 16384) (.box (-5) 45 16384) (.box (-5) 47 16384)),by decide +kernel⟩

private theorem part4n476 : Verified (leaf row4 321350 533490 908730) (-1) 21 8192 :=
  ⟨(.split (.box (-3) 41 16384) (.box (-3) 43 16384) (.box (-1) 41 16384) (.box (-1) 43 16384)),by decide +kernel⟩

private theorem part4n477 : Verified (leaf row4 321350 533490 908730) (-1) 23 8192 :=
  ⟨(.split (.box (-3) 45 16384) (.box (-3) 47 16384) (.box (-1) 45 16384) (.box (-1) 47 16384)),by decide +kernel⟩

private theorem part4n473 : Verified (leaf row4 321350 533490 908730) (-1) 11 4096 :=
  branch (-1) 11 4096 part4n474 part4n475 part4n476 part4n477

private theorem part4n461 : Verified (leaf row4 321350 533490 908730) (-1) 5 2048 :=
  branch (-1) 5 2048 part4n462 part4n463 part4n464 part4n473

private theorem part4n479 : Verified (leaf row4 321350 533490 908730) (-3) 13 4096 :=
  ⟨(.box (-3) 13 4096),by decide +kernel⟩

private theorem part4n480 : Verified (leaf row4 321350 533490 908730) (-3) 15 4096 :=
  ⟨(.box (-3) 15 4096),by decide +kernel⟩

private theorem part4n481 : Verified (leaf row4 321350 533490 908730) (-1) 13 4096 :=
  ⟨(.split (.box (-3) 25 8192) (.box (-3) 27 8192) (.split (.box (-3) 49 16384) (.box (-3) 51 16384) (.box (-1) 49 16384) (.box (-1) 51 16384)) (.split (.box (-3) 53 16384) (.box (-3) 55 16384) (.box (-1) 53 16384) (.box (-1) 55 16384))),by decide +kernel⟩

private theorem part4n482 : Verified (leaf row4 321350 533490 908730) (-1) 15 4096 :=
  ⟨(.split (.box (-3) 29 8192) (.box (-3) 31 8192) (.box (-1) 29 8192) (.box (-1) 31 8192)),by decide +kernel⟩

private theorem part4n478 : Verified (leaf row4 321350 533490 908730) (-1) 7 2048 :=
  branch (-1) 7 2048 part4n479 part4n480 part4n481 part4n482

private theorem part4n458 : Verified (leaf row4 321350 533490 908730) (-1) 3 1024 :=
  branch (-1) 3 1024 part4n459 part4n460 part4n461 part4n478

private theorem part4n418 : Verified (leaf row4 321350 533490 908730) (-1) 1 512 :=
  branch (-1) 1 512 part4n419 part4n420 part4n421 part4n458

private theorem part4n484 : Verified (leaf row4 321350 533490 908730) (-3) 5 1024 :=
  ⟨(.box (-3) 5 1024),by decide +kernel⟩

private theorem part4n485 : Verified (leaf row4 321350 533490 908730) (-3) 7 1024 :=
  ⟨(.box (-3) 7 1024),by decide +kernel⟩

private theorem part4n486 : Verified (leaf row4 321350 533490 908730) (-1) 5 1024 :=
  ⟨(.split (.box (-3) 9 2048) (.box (-3) 11 2048) (.split (.box (-3) 17 4096) (.box (-3) 19 4096) (.split (.box (-3) 33 8192) (.box (-3) 35 8192) (.box (-1) 33 8192) (.box (-1) 35 8192)) (.box (-1) 19 4096)) (.split (.box (-3) 21 4096) (.box (-3) 23 4096) (.box (-1) 21 4096) (.box (-1) 23 4096))),by decide +kernel⟩

private theorem part4n487 : Verified (leaf row4 321350 533490 908730) (-1) 7 1024 :=
  ⟨(.split (.box (-3) 13 2048) (.box (-3) 15 2048) (.box (-1) 13 2048) (.box (-1) 15 2048)),by decide +kernel⟩

private theorem part4n483 : Verified (leaf row4 321350 533490 908730) (-1) 3 512 :=
  branch (-1) 3 512 part4n484 part4n485 part4n486 part4n487

private theorem part4n415 : Verified (leaf row4 321350 533490 908730) (-1) 1 256 :=
  branch (-1) 1 256 part4n416 part4n417 part4n418 part4n483

private theorem part4n489 : Verified (leaf row4 321350 533490 908730) (-3) 5 512 :=
  ⟨(.split (.box (-7) 9 1024) (.box (-7) 11 1024) (.box (-5) 9 1024) (.box (-5) 11 1024)),by decide +kernel⟩

private theorem part4n490 : Verified (leaf row4 321350 533490 908730) (-3) 7 512 :=
  ⟨(.split (.box (-7) 13 1024) (.box (-7) 15 1024) (.box (-5) 13 1024) (.box (-5) 15 1024)),by decide +kernel⟩

private theorem part4n491 : Verified (leaf row4 321350 533490 908730) (-1) 5 512 :=
  ⟨(.split (.box (-3) 9 1024) (.box (-3) 11 1024) (.split (.box (-3) 17 2048) (.box (-3) 19 2048) (.box (-1) 17 2048) (.box (-1) 19 2048)) (.split (.box (-3) 21 2048) (.box (-3) 23 2048) (.box (-1) 21 2048) (.box (-1) 23 2048))),by decide +kernel⟩

private theorem part4n492 : Verified (leaf row4 321350 533490 908730) (-1) 7 512 :=
  ⟨(.split (.box (-3) 13 1024) (.box (-3) 15 1024) (.split (.box (-3) 25 2048) (.box (-3) 27 2048) (.box (-1) 25 2048) (.box (-1) 27 2048)) (.box (-1) 15 1024)),by decide +kernel⟩

private theorem part4n488 : Verified (leaf row4 321350 533490 908730) (-1) 3 256 :=
  branch (-1) 3 256 part4n489 part4n490 part4n491 part4n492

private theorem part4n408 : Verified (leaf row4 321350 533490 908730) (-1) 1 128 :=
  branch (-1) 1 128 part4n409 part4n414 part4n415 part4n488

private theorem part4n494 : Verified (leaf row4 321350 533490 908730) (-3) 5 256 :=
  ⟨(.split (.box (-7) 9 512) (.box (-7) 11 512) (.box (-5) 9 512) (.box (-5) 11 512)),by decide +kernel⟩

private theorem part4n495 : Verified (leaf row4 321350 533490 908730) (-3) 7 256 :=
  ⟨(.split (.box (-7) 13 512) (.box (-7) 15 512) (.box (-5) 13 512) (.box (-5) 15 512)),by decide +kernel⟩

private theorem part4n496 : Verified (leaf row4 321350 533490 908730) (-1) 5 256 :=
  ⟨(.split (.box (-3) 9 512) (.box (-3) 11 512) (.split (.box (-3) 17 1024) (.box (-3) 19 1024) (.box (-1) 17 1024) (.box (-1) 19 1024)) (.split (.box (-3) 21 1024) (.box (-3) 23 1024) (.box (-1) 21 1024) (.box (-1) 23 1024))),by decide +kernel⟩

private theorem part4n497 : Verified (leaf row4 321350 533490 908730) (-1) 7 256 :=
  ⟨(.split (.box (-3) 13 512) (.box (-3) 15 512) (.split (.box (-3) 25 1024) (.box (-3) 27 1024) (.box (-1) 25 1024) (.box (-1) 27 1024)) (.split (.box (-3) 29 1024) (.box (-3) 31 1024) (.box (-1) 29 1024) (.box (-1) 31 1024))),by decide +kernel⟩

private theorem part4n493 : Verified (leaf row4 321350 533490 908730) (-1) 3 128 :=
  branch (-1) 3 128 part4n494 part4n495 part4n496 part4n497

private theorem part4n353 : Verified (leaf row4 321350 533490 908730) (-1) 1 64 :=
  branch (-1) 1 64 part4n354 part4n403 part4n408 part4n493

private theorem part4n499 : Verified (leaf row4 321350 533490 908730) (-3) 5 128 :=
  ⟨(.split (.box (-7) 9 256) (.box (-7) 11 256) (.box (-5) 9 256) (.box (-5) 11 256)),by decide +kernel⟩

private theorem part4n500 : Verified (leaf row4 321350 533490 908730) (-3) 7 128 :=
  ⟨(.split (.box (-7) 13 256) (.box (-7) 15 256) (.box (-5) 13 256) (.box (-5) 15 256)),by decide +kernel⟩

private theorem part4n502 : Verified (leaf row4 321350 533490 908730) (-3) 9 256 :=
  ⟨(.split (.box (-7) 17 512) (.box (-7) 19 512) (.box (-5) 17 512) (.box (-5) 19 512)),by decide +kernel⟩

private theorem part4n503 : Verified (leaf row4 321350 533490 908730) (-3) 11 256 :=
  ⟨(.box (-3) 11 256),by decide +kernel⟩

private theorem part4n504 : Verified (leaf row4 321350 533490 908730) (-1) 9 256 :=
  ⟨(.split (.box (-3) 17 512) (.box (-3) 19 512) (.split (.box (-3) 33 1024) (.box (-3) 35 1024) (.box (-1) 33 1024) (.box (-1) 35 1024)) (.split (.box (-3) 37 1024) (.box (-3) 39 1024) (.box (-1) 37 1024) (.box (-1) 39 1024))),by decide +kernel⟩

private theorem part4n505 : Verified (leaf row4 321350 533490 908730) (-1) 11 256 :=
  ⟨(.split (.box (-3) 21 512) (.box (-3) 23 512) (.split (.box (-3) 41 1024) (.box (-3) 43 1024) (.box (-1) 41 1024) (.box (-1) 43 1024)) (.split (.box (-3) 45 1024) (.box (-3) 47 1024) (.box (-1) 45 1024) (.box (-1) 47 1024))),by decide +kernel⟩

private theorem part4n501 : Verified (leaf row4 321350 533490 908730) (-1) 5 128 :=
  branch (-1) 5 128 part4n502 part4n503 part4n504 part4n505

private theorem part4n507 : Verified (leaf row4 321350 533490 908730) (-3) 13 256 :=
  ⟨(.box (-3) 13 256),by decide +kernel⟩

private theorem part4n508 : Verified (leaf row4 321350 533490 908730) (-3) 15 256 :=
  ⟨(.box (-3) 15 256),by decide +kernel⟩

private theorem part4n509 : Verified (leaf row4 321350 533490 908730) (-1) 13 256 :=
  ⟨(.split (.box (-3) 25 512) (.box (-3) 27 512) (.split (.box (-3) 49 1024) (.box (-3) 51 1024) (.box (-1) 49 1024) (.box (-1) 51 1024)) (.split (.box (-3) 53 1024) (.box (-3) 55 1024) (.box (-1) 53 1024) (.box (-1) 55 1024))),by decide +kernel⟩

private theorem part4n510 : Verified (leaf row4 321350 533490 908730) (-1) 15 256 :=
  ⟨(.split (.box (-3) 29 512) (.box (-3) 31 512) (.split (.box (-3) 57 1024) (.box (-3) 59 1024) (.box (-1) 57 1024) (.box (-1) 59 1024)) (.split (.box (-3) 61 1024) (.box (-3) 63 1024) (.box (-1) 61 1024) (.box (-1) 63 1024))),by decide +kernel⟩

private theorem part4n506 : Verified (leaf row4 321350 533490 908730) (-1) 7 128 :=
  branch (-1) 7 128 part4n507 part4n508 part4n509 part4n510

private theorem part4n498 : Verified (leaf row4 321350 533490 908730) (-1) 3 64 :=
  branch (-1) 3 64 part4n499 part4n500 part4n501 part4n506

private theorem part4n338 : Verified (leaf row4 321350 533490 908730) (-1) 1 32 :=
  branch (-1) 1 32 part4n339 part4n348 part4n353 part4n498

private theorem part4n512 : Verified (leaf row4 321350 533490 908730) (-3) 5 64 :=
  ⟨(.split (.box (-7) 9 128) (.box (-7) 11 128) (.box (-5) 9 128) (.box (-5) 11 128)),by decide +kernel⟩

private theorem part4n513 : Verified (leaf row4 321350 533490 908730) (-3) 7 64 :=
  ⟨(.split (.box (-7) 13 128) (.box (-7) 15 128) (.box (-5) 13 128) (.box (-5) 15 128)),by decide +kernel⟩

private theorem part4n515 : Verified (leaf row4 321350 533490 908730) (-3) 9 128 :=
  ⟨(.split (.box (-7) 17 256) (.box (-7) 19 256) (.box (-5) 17 256) (.box (-5) 19 256)),by decide +kernel⟩

private theorem part4n516 : Verified (leaf row4 321350 533490 908730) (-3) 11 128 :=
  ⟨(.box (-3) 11 128),by decide +kernel⟩

private theorem part4n518 : Verified (leaf row4 321350 533490 908730) (-3) 17 256 :=
  ⟨(.box (-3) 17 256),by decide +kernel⟩

private theorem part4n519 : Verified (leaf row4 321350 533490 908730) (-3) 19 256 :=
  ⟨(.box (-3) 19 256),by decide +kernel⟩

private theorem part4n520 : Verified (leaf row4 321350 533490 908730) (-1) 17 256 :=
  ⟨(.split (.box (-3) 33 512) (.box (-3) 35 512) (.split (.box (-3) 65 1024) (.box (-3) 67 1024) (.box (-1) 65 1024) (.box (-1) 67 1024)) (.split (.box (-3) 69 1024) (.box (-3) 71 1024) (.box (-1) 69 1024) (.box (-1) 71 1024))),by decide +kernel⟩

private theorem part4n521 : Verified (leaf row4 321350 533490 908730) (-1) 19 256 :=
  ⟨(.split (.box (-3) 37 512) (.box (-3) 39 512) (.split (.box (-3) 73 1024) (.box (-3) 75 1024) (.box (-1) 73 1024) (.box (-1) 75 1024)) (.split (.box (-3) 77 1024) (.box (-3) 79 1024) (.box (-1) 77 1024) (.box (-1) 79 1024))),by decide +kernel⟩

private theorem part4n517 : Verified (leaf row4 321350 533490 908730) (-1) 9 128 :=
  branch (-1) 9 128 part4n518 part4n519 part4n520 part4n521

private theorem part4n522 : Verified (leaf row4 321350 533490 908730) (-1) 11 128 :=
  ⟨(.split (.box (-3) 21 256) (.box (-3) 23 256) (.split (.box (-3) 41 512) (.box (-3) 43 512) (.box (-1) 41 512) (.box (-1) 43 512)) (.split (.box (-3) 45 512) (.box (-3) 47 512) (.box (-1) 45 512) (.box (-1) 47 512))),by decide +kernel⟩

private theorem part4n514 : Verified (leaf row4 321350 533490 908730) (-1) 5 64 :=
  branch (-1) 5 64 part4n515 part4n516 part4n517 part4n522

private theorem part4n523 : Verified (leaf row4 321350 533490 908730) (-1) 7 64 :=
  ⟨(.split (.box (-3) 13 128) (.box (-3) 15 128) (.split (.box (-3) 25 256) (.box (-3) 27 256) (.split (.box (-3) 49 512) (.box (-3) 51 512) (.box (-1) 49 512) (.box (-1) 51 512)) (.box (-1) 27 256)) (.split (.box (-3) 29 256) (.box (-3) 31 256) (.box (-1) 29 256) (.box (-1) 31 256))),by decide +kernel⟩

private theorem part4n511 : Verified (leaf row4 321350 533490 908730) (-1) 3 32 :=
  branch (-1) 3 32 part4n512 part4n513 part4n514 part4n523

private theorem part4n323 : Verified (leaf row4 321350 533490 908730) (-1) 1 16 :=
  branch (-1) 1 16 part4n324 part4n333 part4n338 part4n511

private theorem part4n525 : Verified (leaf row4 321350 533490 908730) (-3) 5 32 :=
  ⟨(.split (.box (-7) 9 64) (.box (-7) 11 64) (.box (-5) 9 64) (.box (-5) 11 64)),by decide +kernel⟩

private theorem part4n526 : Verified (leaf row4 321350 533490 908730) (-3) 7 32 :=
  ⟨(.split (.box (-7) 13 64) (.box (-7) 15 64) (.box (-5) 13 64) (.box (-5) 15 64)),by decide +kernel⟩

private theorem part4n527 : Verified (leaf row4 321350 533490 908730) (-1) 5 32 :=
  ⟨(.split (.box (-3) 9 64) (.box (-3) 11 64) (.split (.box (-3) 17 128) (.box (-3) 19 128) (.split (.box (-3) 33 256) (.box (-3) 35 256) (.box (-1) 33 256) (.box (-1) 35 256)) (.box (-1) 19 128)) (.split (.box (-3) 21 128) (.box (-3) 23 128) (.box (-1) 21 128) (.box (-1) 23 128))),by decide +kernel⟩

private theorem part4n528 : Verified (leaf row4 321350 533490 908730) (-1) 7 32 :=
  ⟨(.split (.box (-3) 13 64) (.box (-3) 15 64) (.split (.box (-3) 25 128) (.box (-3) 27 128) (.box (-1) 25 128) (.box (-1) 27 128)) (.box (-1) 15 64)),by decide +kernel⟩

private theorem part4n524 : Verified (leaf row4 321350 533490 908730) (-1) 3 16 :=
  branch (-1) 3 16 part4n525 part4n526 part4n527 part4n528

private theorem part4n312 : Verified (leaf row4 321350 533490 908730) (-1) 1 8 :=
  branch (-1) 1 8 part4n313 part4n322 part4n323 part4n524

private theorem part4n530 : Verified (leaf row4 321350 533490 908730) (-3) 5 16 :=
  ⟨(.box (-3) 5 16),by decide +kernel⟩

private theorem part4n531 : Verified (leaf row4 321350 533490 908730) (-3) 7 16 :=
  ⟨(.box (-3) 7 16),by decide +kernel⟩

private theorem part4n532 : Verified (leaf row4 321350 533490 908730) (-1) 5 16 :=
  ⟨(.split (.split (.box (-7) 17 64) (.box (-7) 19 64) (.box (-5) 17 64) (.box (-5) 19 64)) (.box (-3) 11 32) (.split (.box (-3) 17 64) (.box (-3) 19 64) (.box (-1) 17 64) (.box (-1) 19 64)) (.split (.box (-3) 21 64) (.box (-3) 23 64) (.box (-1) 21 64) (.box (-1) 23 64))),by decide +kernel⟩

private theorem part4n533 : Verified (leaf row4 321350 533490 908730) (-1) 7 16 :=
  ⟨(.box (-1) 7 16),by decide +kernel⟩

private theorem part4n529 : Verified (leaf row4 321350 533490 908730) (-1) 3 8 :=
  branch (-1) 3 8 part4n530 part4n531 part4n532 part4n533

private theorem part4n301 : Verified (leaf row4 321350 533490 908730) (-1) 1 4 :=
  branch (-1) 1 4 part4n302 part4n311 part4n312 part4n529

private theorem part4n534 : Verified (leaf row4 321350 533490 908730) (-1) 3 4 :=
  ⟨(.box (-1) 3 4),by decide +kernel⟩

private theorem part4n298 : Verified (leaf row4 321350 533490 908730) (-1) 1 2 :=
  branch (-1) 1 2 part4n299 part4n300 part4n301 part4n534

private theorem part4n536 : Verified (leaf row4 321350 533490 908730) 1 (-3) 4 :=
  ⟨(.box 1 (-3) 4),by decide +kernel⟩

private theorem part4n538 : Verified (leaf row4 321350 533490 908730) 1 (-3) 8 :=
  ⟨(.box 1 (-3) 8),by decide +kernel⟩

private theorem part4n540 : Verified (leaf row4 321350 533490 908730) 1 (-3) 16 :=
  ⟨(.box 1 (-3) 16),by decide +kernel⟩

private theorem part4n542 : Verified (leaf row4 321350 533490 908730) 1 (-3) 32 :=
  ⟨(.box 1 (-3) 32),by decide +kernel⟩

private theorem part4n544 : Verified (leaf row4 321350 533490 908730) 1 (-3) 64 :=
  ⟨(.box 1 (-3) 64),by decide +kernel⟩

private theorem part4n546 : Verified (leaf row4 321350 533490 908730) 1 (-3) 128 :=
  ⟨(.box 1 (-3) 128),by decide +kernel⟩

private theorem part4n547 : Verified (leaf row4 321350 533490 908730) 1 (-1) 128 :=
  ⟨(.split (.box 1 (-3) 256) (.split (.box 1 (-3) 512) (.split (.box 1 (-3) 1024) (.split (.box 1 (-3) 2048) (.split (.box 1 (-3) 4096) (.box 1 (-1) 4096) (.box 3 (-3) 4096) (.box 3 (-1) 4096)) (.box 3 (-3) 2048) (.box 3 (-1) 2048)) (.box 3 (-3) 1024) (.box 3 (-1) 1024)) (.box 3 (-3) 512) (.box 3 (-1) 512)) (.box 3 (-3) 256) (.box 3 (-1) 256)),by decide +kernel⟩

private theorem part4n548 : Verified (leaf row4 321350 533490 908730) 3 (-3) 128 :=
  ⟨(.box 3 (-3) 128),by decide +kernel⟩

private theorem part4n549 : Verified (leaf row4 321350 533490 908730) 3 (-1) 128 :=
  ⟨(.box 3 (-1) 128),by decide +kernel⟩

private theorem part4n545 : Verified (leaf row4 321350 533490 908730) 1 (-1) 64 :=
  branch 1 (-1) 64 part4n546 part4n547 part4n548 part4n549

private theorem part4n550 : Verified (leaf row4 321350 533490 908730) 3 (-3) 64 :=
  ⟨(.box 3 (-3) 64),by decide +kernel⟩

private theorem part4n551 : Verified (leaf row4 321350 533490 908730) 3 (-1) 64 :=
  ⟨(.box 3 (-1) 64),by decide +kernel⟩

private theorem part4n543 : Verified (leaf row4 321350 533490 908730) 1 (-1) 32 :=
  branch 1 (-1) 32 part4n544 part4n545 part4n550 part4n551

private theorem part4n552 : Verified (leaf row4 321350 533490 908730) 3 (-3) 32 :=
  ⟨(.box 3 (-3) 32),by decide +kernel⟩

private theorem part4n553 : Verified (leaf row4 321350 533490 908730) 3 (-1) 32 :=
  ⟨(.box 3 (-1) 32),by decide +kernel⟩

private theorem part4n541 : Verified (leaf row4 321350 533490 908730) 1 (-1) 16 :=
  branch 1 (-1) 16 part4n542 part4n543 part4n552 part4n553

private theorem part4n554 : Verified (leaf row4 321350 533490 908730) 3 (-3) 16 :=
  ⟨(.box 3 (-3) 16),by decide +kernel⟩

private theorem part4n555 : Verified (leaf row4 321350 533490 908730) 3 (-1) 16 :=
  ⟨(.box 3 (-1) 16),by decide +kernel⟩

private theorem part4n539 : Verified (leaf row4 321350 533490 908730) 1 (-1) 8 :=
  branch 1 (-1) 8 part4n540 part4n541 part4n554 part4n555

private theorem part4n556 : Verified (leaf row4 321350 533490 908730) 3 (-3) 8 :=
  ⟨(.box 3 (-3) 8),by decide +kernel⟩

private theorem part4n557 : Verified (leaf row4 321350 533490 908730) 3 (-1) 8 :=
  ⟨(.box 3 (-1) 8),by decide +kernel⟩

private theorem part4n537 : Verified (leaf row4 321350 533490 908730) 1 (-1) 4 :=
  branch 1 (-1) 4 part4n538 part4n539 part4n556 part4n557

private theorem part4n558 : Verified (leaf row4 321350 533490 908730) 3 (-3) 4 :=
  ⟨(.box 3 (-3) 4),by decide +kernel⟩

private theorem part4n559 : Verified (leaf row4 321350 533490 908730) 3 (-1) 4 :=
  ⟨(.box 3 (-1) 4),by decide +kernel⟩

private theorem part4n535 : Verified (leaf row4 321350 533490 908730) 1 (-1) 2 :=
  branch 1 (-1) 2 part4n536 part4n537 part4n558 part4n559

private theorem part4n570 : Verified (leaf row4 321350 533490 908730) 1 1 2048 :=
  ⟨(.split (.box 1 1 4096) (.box 1 3 4096) (.box 3 1 4096) (.box 3 3 4096)),by decide +kernel⟩

private theorem part4n571 : Verified (leaf row4 321350 533490 908730) 1 3 2048 :=
  ⟨(.split (.box 1 5 4096) (.split (.box 1 13 8192) (.box 1 15 8192) (.box 3 13 8192) (.box 3 15 8192)) (.split (.box 5 9 8192) (.box 5 11 8192) (.box 7 9 8192) (.box 7 11 8192)) (.split (.box 5 13 8192) (.box 5 15 8192) (.box 7 13 8192) (.box 7 15 8192))),by decide +kernel⟩

private theorem part4n572 : Verified (leaf row4 321350 533490 908730) 3 1 2048 :=
  ⟨(.split (.box 5 1 4096) (.split (.box 9 5 8192) (.box 9 7 8192) (.box 11 5 8192) (.box 11 7 8192)) (.box 7 1 4096) (.box 7 3 4096)),by decide +kernel⟩

private theorem part4n574 : Verified (leaf row4 321350 533490 908730) 5 5 4096 :=
  ⟨(.split (.box 9 9 8192) (.box 9 11 8192) (.box 11 9 8192) (.split (.box 21 21 16384) (.box 21 23 16384) (.box 23 21 16384) (.box 23 23 16384))),by decide +kernel⟩

private theorem part4n575 : Verified (leaf row4 321350 533490 908730) 5 7 4096 :=
  ⟨(.split (.box 9 13 8192) (.box 9 15 8192) (.split (.box 21 25 16384) (.box 21 27 16384) (.box 23 25 16384) (.box 23 27 16384)) (.split (.box 21 29 16384) (.box 21 31 16384) (.box 23 29 16384) (.box 23 31 16384))),by decide +kernel⟩

private theorem part4n576 : Verified (leaf row4 321350 533490 908730) 7 5 4096 :=
  ⟨(.split (.box 13 9 8192) (.split (.box 25 21 16384) (.box 25 23 16384) (.box 27 21 16384) (.box 27 23 16384)) (.box 15 9 8192) (.box 15 11 8192)),by decide +kernel⟩

private theorem part4n578 : Verified (leaf row4 321350 533490 908730) 13 13 8192 :=
  ⟨(.split (.box 25 25 16384) (.box 25 27 16384) (.box 27 25 16384) (.split (.box 53 53 32768) (.box 53 55 32768) (.box 55 53 32768) (.box 55 55 32768))),by decide +kernel⟩

private theorem part4n579 : Verified (leaf row4 321350 533490 908730) 13 15 8192 :=
  ⟨(.split (.box 25 29 16384) (.box 25 31 16384) (.split (.box 53 57 32768) (.box 53 59 32768) (.box 55 57 32768) (.box 55 59 32768)) (.box 27 31 16384)),by decide +kernel⟩

private theorem part4n580 : Verified (leaf row4 321350 533490 908730) 15 13 8192 :=
  ⟨(.split (.box 29 25 16384) (.split (.box 57 53 32768) (.box 57 55 32768) (.box 59 53 32768) (.box 59 55 32768)) (.box 31 25 16384) (.box 31 27 16384)),by decide +kernel⟩

private theorem part4n581 : Verified (leaf row4 321350 533490 908730) 15 15 8192 :=
  ⟨(.split (.split (.box 57 57 32768) (.box 57 59 32768) (.box 59 57 32768) (.box 59 59 32768)) (.box 29 31 16384) (.box 31 29 16384) (.box 31 31 16384)),by decide +kernel⟩

private theorem part4n577 : Verified (leaf row4 321350 533490 908730) 7 7 4096 :=
  branch 7 7 4096 part4n578 part4n579 part4n580 part4n581

private theorem part4n573 : Verified (leaf row4 321350 533490 908730) 3 3 2048 :=
  branch 3 3 2048 part4n574 part4n575 part4n576 part4n577

private theorem part4n569 : Verified (leaf row4 321350 533490 908730) 1 1 1024 :=
  branch 1 1 1024 part4n570 part4n571 part4n572 part4n573

private theorem part4n584 : Verified (leaf row4 321350 533490 908730) 1 9 4096 :=
  ⟨(.split (.box 1 17 8192) (.split (.box 1 37 16384) (.box 1 39 16384) (.box 3 37 16384) (.box 3 39 16384)) (.box 3 17 8192) (.box 3 19 8192)),by decide +kernel⟩

private theorem part4n585 : Verified (leaf row4 321350 533490 908730) 1 11 4096 :=
  ⟨(.split (.split (.box 1 41 16384) (.box 1 43 16384) (.box 3 41 16384) (.box 3 43 16384)) (.split (.box 1 45 16384) (.box 1 47 16384) (.box 3 45 16384) (.box 3 47 16384)) (.box 3 21 8192) (.box 3 23 8192)),by decide +kernel⟩

private theorem part4n586 : Verified (leaf row4 321350 533490 908730) 3 9 4096 :=
  ⟨(.box 3 9 4096),by decide +kernel⟩

private theorem part4n587 : Verified (leaf row4 321350 533490 908730) 3 11 4096 :=
  ⟨(.box 3 11 4096),by decide +kernel⟩

private theorem part4n583 : Verified (leaf row4 321350 533490 908730) 1 5 2048 :=
  branch 1 5 2048 part4n584 part4n585 part4n586 part4n587

private theorem part4n588 : Verified (leaf row4 321350 533490 908730) 1 7 2048 :=
  ⟨(.split (.split (.split (.box 1 49 16384) (.box 1 51 16384) (.box 3 49 16384) (.box 3 51 16384)) (.box 1 27 8192) (.box 3 25 8192) (.box 3 27 8192)) (.split (.box 1 29 8192) (.box 1 31 8192) (.box 3 29 8192) (.box 3 31 8192)) (.box 3 13 4096) (.box 3 15 4096)),by decide +kernel⟩

private theorem part4n590 : Verified (leaf row4 321350 533490 908730) 5 9 4096 :=
  ⟨(.split (.box 9 17 8192) (.box 9 19 8192) (.box 11 17 8192) (.box 11 19 8192)),by decide +kernel⟩

private theorem part4n591 : Verified (leaf row4 321350 533490 908730) 5 11 4096 :=
  ⟨(.box 5 11 4096),by decide +kernel⟩

private theorem part4n592 : Verified (leaf row4 321350 533490 908730) 7 9 4096 :=
  ⟨(.split (.split (.box 25 33 16384) (.box 25 35 16384) (.box 27 33 16384) (.box 27 35 16384)) (.box 13 19 8192) (.split (.box 29 33 16384) (.box 29 35 16384) (.box 31 33 16384) (.box 31 35 16384)) (.box 15 19 8192)),by decide +kernel⟩

private theorem part4n593 : Verified (leaf row4 321350 533490 908730) 7 11 4096 :=
  ⟨(.split (.box 13 21 8192) (.box 13 23 8192) (.box 15 21 8192) (.box 15 23 8192)),by decide +kernel⟩

private theorem part4n589 : Verified (leaf row4 321350 533490 908730) 3 5 2048 :=
  branch 3 5 2048 part4n590 part4n591 part4n592 part4n593

private theorem part4n594 : Verified (leaf row4 321350 533490 908730) 3 7 2048 :=
  ⟨(.split (.box 5 13 4096) (.box 5 15 4096) (.box 7 13 4096) (.box 7 15 4096)),by decide +kernel⟩

private theorem part4n582 : Verified (leaf row4 321350 533490 908730) 1 3 1024 :=
  branch 1 3 1024 part4n583 part4n588 part4n589 part4n594

private theorem part4n595 : Verified (leaf row4 321350 533490 908730) 3 1 1024 :=
  ⟨(.split (.box 5 1 2048) (.split (.box 9 5 4096) (.split (.box 17 13 8192) (.split (.box 33 29 16384) (.box 33 31 16384) (.box 35 29 16384) (.box 35 31 16384)) (.box 19 13 8192) (.box 19 15 8192)) (.box 11 5 4096) (.box 11 7 4096)) (.box 7 1 2048) (.box 7 3 2048)),by decide +kernel⟩

private theorem part4n597 : Verified (leaf row4 321350 533490 908730) 5 5 2048 :=
  ⟨(.split (.split (.split (.box 33 33 16384) (.box 33 35 16384) (.box 35 33 16384) (.box 35 35 16384)) (.box 17 19 8192) (.box 19 17 8192) (.box 19 19 8192)) (.box 9 11 4096) (.box 11 9 4096) (.box 11 11 4096)),by decide +kernel⟩

private theorem part4n598 : Verified (leaf row4 321350 533490 908730) 5 7 2048 :=
  ⟨(.split (.box 9 13 4096) (.box 9 15 4096) (.box 11 13 4096) (.box 11 15 4096)),by decide +kernel⟩

private theorem part4n599 : Verified (leaf row4 321350 533490 908730) 7 5 2048 :=
  ⟨(.split (.box 13 9 4096) (.box 13 11 4096) (.box 15 9 4096) (.box 15 11 4096)),by decide +kernel⟩

private theorem part4n600 : Verified (leaf row4 321350 533490 908730) 7 7 2048 :=
  ⟨(.split (.box 13 13 4096) (.box 13 15 4096) (.box 15 13 4096) (.box 15 15 4096)),by decide +kernel⟩

private theorem part4n596 : Verified (leaf row4 321350 533490 908730) 3 3 1024 :=
  branch 3 3 1024 part4n597 part4n598 part4n599 part4n600

private theorem part4n568 : Verified (leaf row4 321350 533490 908730) 1 1 512 :=
  branch 1 1 512 part4n569 part4n582 part4n595 part4n596

private theorem part4n603 : Verified (leaf row4 321350 533490 908730) 1 9 2048 :=
  ⟨(.split (.box 1 17 4096) (.box 1 19 4096) (.box 3 17 4096) (.box 3 19 4096)),by decide +kernel⟩

private theorem part4n604 : Verified (leaf row4 321350 533490 908730) 1 11 2048 :=
  ⟨(.split (.box 1 21 4096) (.box 1 23 4096) (.box 3 21 4096) (.box 3 23 4096)),by decide +kernel⟩

private theorem part4n605 : Verified (leaf row4 321350 533490 908730) 3 9 2048 :=
  ⟨(.split (.box 5 17 4096) (.box 5 19 4096) (.box 7 17 4096) (.box 7 19 4096)),by decide +kernel⟩

private theorem part4n606 : Verified (leaf row4 321350 533490 908730) 3 11 2048 :=
  ⟨(.split (.box 5 21 4096) (.box 5 23 4096) (.box 7 21 4096) (.box 7 23 4096)),by decide +kernel⟩

private theorem part4n602 : Verified (leaf row4 321350 533490 908730) 1 5 1024 :=
  branch 1 5 1024 part4n603 part4n604 part4n605 part4n606

private theorem part4n607 : Verified (leaf row4 321350 533490 908730) 1 7 1024 :=
  ⟨(.split (.split (.box 1 25 4096) (.box 1 27 4096) (.box 3 25 4096) (.box 3 27 4096)) (.box 1 15 2048) (.split (.box 5 25 4096) (.box 5 27 4096) (.box 7 25 4096) (.box 7 27 4096)) (.split (.box 5 29 4096) (.box 5 31 4096) (.box 7 29 4096) (.box 7 31 4096))),by decide +kernel⟩

private theorem part4n608 : Verified (leaf row4 321350 533490 908730) 3 5 1024 :=
  ⟨(.split (.box 5 9 2048) (.box 5 11 2048) (.box 7 9 2048) (.box 7 11 2048)),by decide +kernel⟩

private theorem part4n609 : Verified (leaf row4 321350 533490 908730) 3 7 1024 :=
  ⟨(.split (.box 5 13 2048) (.box 5 15 2048) (.box 7 13 2048) (.box 7 15 2048)),by decide +kernel⟩

private theorem part4n601 : Verified (leaf row4 321350 533490 908730) 1 3 512 :=
  branch 1 3 512 part4n602 part4n607 part4n608 part4n609

private theorem part4n610 : Verified (leaf row4 321350 533490 908730) 3 1 512 :=
  ⟨(.split (.box 5 1 1024) (.split (.box 9 5 2048) (.box 9 7 2048) (.box 11 5 2048) (.box 11 7 2048)) (.box 7 1 1024) (.box 7 3 1024)),by decide +kernel⟩

private theorem part4n611 : Verified (leaf row4 321350 533490 908730) 3 3 512 :=
  ⟨(.split (.split (.box 9 9 2048) (.box 9 11 2048) (.box 11 9 2048) (.box 11 11 2048)) (.split (.box 9 13 2048) (.box 9 15 2048) (.box 11 13 2048) (.box 11 15 2048)) (.split (.box 13 9 2048) (.box 13 11 2048) (.box 15 9 2048) (.box 15 11 2048)) (.box 7 7 1024)),by decide +kernel⟩

private theorem part4n567 : Verified (leaf row4 321350 533490 908730) 1 1 256 :=
  branch 1 1 256 part4n568 part4n601 part4n610 part4n611

private theorem part4n614 : Verified (leaf row4 321350 533490 908730) 1 9 1024 :=
  ⟨(.split (.box 1 17 2048) (.box 1 19 2048) (.box 3 17 2048) (.box 3 19 2048)),by decide +kernel⟩

private theorem part4n615 : Verified (leaf row4 321350 533490 908730) 1 11 1024 :=
  ⟨(.split (.box 1 21 2048) (.box 1 23 2048) (.box 3 21 2048) (.box 3 23 2048)),by decide +kernel⟩

private theorem part4n616 : Verified (leaf row4 321350 533490 908730) 3 9 1024 :=
  ⟨(.split (.box 5 17 2048) (.box 5 19 2048) (.box 7 17 2048) (.box 7 19 2048)),by decide +kernel⟩

private theorem part4n617 : Verified (leaf row4 321350 533490 908730) 3 11 1024 :=
  ⟨(.split (.box 5 21 2048) (.box 5 23 2048) (.box 7 21 2048) (.box 7 23 2048)),by decide +kernel⟩

private theorem part4n613 : Verified (leaf row4 321350 533490 908730) 1 5 512 :=
  branch 1 5 512 part4n614 part4n615 part4n616 part4n617

private theorem part4n619 : Verified (leaf row4 321350 533490 908730) 1 13 1024 :=
  ⟨(.split (.box 1 25 2048) (.box 1 27 2048) (.box 3 25 2048) (.box 3 27 2048)),by decide +kernel⟩

private theorem part4n620 : Verified (leaf row4 321350 533490 908730) 1 15 1024 :=
  ⟨(.split (.box 1 29 2048) (.box 1 31 2048) (.box 3 29 2048) (.box 3 31 2048)),by decide +kernel⟩

private theorem part4n621 : Verified (leaf row4 321350 533490 908730) 3 13 1024 :=
  ⟨(.split (.box 5 25 2048) (.box 5 27 2048) (.box 7 25 2048) (.box 7 27 2048)),by decide +kernel⟩

private theorem part4n622 : Verified (leaf row4 321350 533490 908730) 3 15 1024 :=
  ⟨(.split (.box 5 29 2048) (.box 5 31 2048) (.box 7 29 2048) (.box 7 31 2048)),by decide +kernel⟩

private theorem part4n618 : Verified (leaf row4 321350 533490 908730) 1 7 512 :=
  branch 1 7 512 part4n619 part4n620 part4n621 part4n622

private theorem part4n623 : Verified (leaf row4 321350 533490 908730) 3 5 512 :=
  ⟨(.split (.box 5 9 1024) (.box 5 11 1024) (.box 7 9 1024) (.box 7 11 1024)),by decide +kernel⟩

private theorem part4n624 : Verified (leaf row4 321350 533490 908730) 3 7 512 :=
  ⟨(.split (.box 5 13 1024) (.box 5 15 1024) (.box 7 13 1024) (.box 7 15 1024)),by decide +kernel⟩

private theorem part4n612 : Verified (leaf row4 321350 533490 908730) 1 3 256 :=
  branch 1 3 256 part4n613 part4n618 part4n623 part4n624

private theorem part4n625 : Verified (leaf row4 321350 533490 908730) 3 1 256 :=
  ⟨(.split (.box 5 1 512) (.split (.box 9 5 1024) (.box 9 7 1024) (.box 11 5 1024) (.box 11 7 1024)) (.box 7 1 512) (.box 7 3 512)),by decide +kernel⟩

private theorem part4n626 : Verified (leaf row4 321350 533490 908730) 3 3 256 :=
  ⟨(.split (.split (.box 9 9 1024) (.box 9 11 1024) (.box 11 9 1024) (.box 11 11 1024)) (.split (.box 9 13 1024) (.box 9 15 1024) (.box 11 13 1024) (.box 11 15 1024)) (.split (.box 13 9 1024) (.box 13 11 1024) (.box 15 9 1024) (.box 15 11 1024)) (.box 7 7 512)),by decide +kernel⟩

private theorem part4n566 : Verified (leaf row4 321350 533490 908730) 1 1 128 :=
  branch 1 1 128 part4n567 part4n612 part4n625 part4n626

private theorem part4n630 : Verified (leaf row4 321350 533490 908730) 1 17 1024 :=
  ⟨(.split (.box 1 33 2048) (.box 1 35 2048) (.box 3 33 2048) (.box 3 35 2048)),by decide +kernel⟩

private theorem part4n631 : Verified (leaf row4 321350 533490 908730) 1 19 1024 :=
  ⟨(.split (.box 1 37 2048) (.box 1 39 2048) (.box 3 37 2048) (.box 3 39 2048)),by decide +kernel⟩

private theorem part4n632 : Verified (leaf row4 321350 533490 908730) 3 17 1024 :=
  ⟨(.split (.box 5 33 2048) (.box 5 35 2048) (.box 7 33 2048) (.box 7 35 2048)),by decide +kernel⟩

private theorem part4n633 : Verified (leaf row4 321350 533490 908730) 3 19 1024 :=
  ⟨(.split (.box 5 37 2048) (.split (.box 9 77 4096) (.box 9 79 4096) (.box 11 77 4096) (.box 11 79 4096)) (.box 7 37 2048) (.box 7 39 2048)),by decide +kernel⟩

private theorem part4n629 : Verified (leaf row4 321350 533490 908730) 1 9 512 :=
  branch 1 9 512 part4n630 part4n631 part4n632 part4n633

private theorem part4n635 : Verified (leaf row4 321350 533490 908730) 1 21 1024 :=
  ⟨(.split (.box 1 41 2048) (.box 1 43 2048) (.split (.box 5 81 4096) (.box 5 83 4096) (.box 7 81 4096) (.box 7 83 4096)) (.split (.box 5 85 4096) (.box 5 87 4096) (.box 7 85 4096) (.box 7 87 4096))),by decide +kernel⟩

private theorem part4n637 : Verified (leaf row4 321350 533490 908730) 1 45 2048 :=
  ⟨(.box 1 45 2048),by decide +kernel⟩

private theorem part4n638 : Verified (leaf row4 321350 533490 908730) 1 47 2048 :=
  ⟨(.box 1 47 2048),by decide +kernel⟩

private theorem part4n639 : Verified (leaf row4 321350 533490 908730) 3 45 2048 :=
  ⟨(.split (.box 5 89 4096) (.box 5 91 4096) (.box 7 89 4096) (.box 7 91 4096)),by decide +kernel⟩

private theorem part4n640 : Verified (leaf row4 321350 533490 908730) 3 47 2048 :=
  ⟨(.split (.box 5 93 4096) (.box 5 95 4096) (.split (.box 13 185 8192) (.box 13 187 8192) (.box 15 185 8192) (.box 15 187 8192)) (.split (.box 13 189 8192) (.box 13 191 8192) (.box 15 189 8192) (.box 15 191 8192))),by decide +kernel⟩

private theorem part4n636 : Verified (leaf row4 321350 533490 908730) 1 23 1024 :=
  branch 1 23 1024 part4n637 part4n638 part4n639 part4n640

private theorem part4n641 : Verified (leaf row4 321350 533490 908730) 3 21 1024 :=
  ⟨(.split (.split (.box 9 81 4096) (.box 9 83 4096) (.box 11 81 4096) (.box 11 83 4096)) (.split (.box 9 85 4096) (.box 9 87 4096) (.box 11 85 4096) (.box 11 87 4096)) (.box 7 41 2048) (.box 7 43 2048)),by decide +kernel⟩

private theorem part4n643 : Verified (leaf row4 321350 533490 908730) 5 45 2048 :=
  ⟨(.split (.box 9 89 4096) (.box 9 91 4096) (.box 11 89 4096) (.box 11 91 4096)),by decide +kernel⟩

private theorem part4n644 : Verified (leaf row4 321350 533490 908730) 5 47 2048 :=
  ⟨(.split (.split (.box 17 185 8192) (.box 17 187 8192) (.box 19 185 8192) (.box 19 187 8192)) (.split (.box 17 189 8192) (.box 17 191 8192) (.box 19 189 8192) (.box 19 191 8192)) (.box 11 93 4096) (.box 11 95 4096)),by decide +kernel⟩

private theorem part4n645 : Verified (leaf row4 321350 533490 908730) 7 45 2048 :=
  ⟨(.box 7 45 2048),by decide +kernel⟩

private theorem part4n646 : Verified (leaf row4 321350 533490 908730) 7 47 2048 :=
  ⟨(.box 7 47 2048),by decide +kernel⟩

private theorem part4n642 : Verified (leaf row4 321350 533490 908730) 3 23 1024 :=
  branch 3 23 1024 part4n643 part4n644 part4n645 part4n646

private theorem part4n634 : Verified (leaf row4 321350 533490 908730) 1 11 512 :=
  branch 1 11 512 part4n635 part4n636 part4n641 part4n642

private theorem part4n647 : Verified (leaf row4 321350 533490 908730) 3 9 512 :=
  ⟨(.split (.box 5 17 1024) (.split (.box 9 37 2048) (.box 9 39 2048) (.box 11 37 2048) (.box 11 39 2048)) (.box 7 17 1024) (.box 7 19 1024)),by decide +kernel⟩

private theorem part4n648 : Verified (leaf row4 321350 533490 908730) 3 11 512 :=
  ⟨(.split (.split (.box 9 41 2048) (.box 9 43 2048) (.box 11 41 2048) (.box 11 43 2048)) (.split (.box 9 45 2048) (.box 9 47 2048) (.box 11 45 2048) (.box 11 47 2048)) (.box 7 21 1024) (.box 7 23 1024)),by decide +kernel⟩

private theorem part4n628 : Verified (leaf row4 321350 533490 908730) 1 5 256 :=
  branch 1 5 256 part4n629 part4n634 part4n647 part4n648

private theorem part4n652 : Verified (leaf row4 321350 533490 908730) 1 49 2048 :=
  ⟨(.box 1 49 2048),by decide +kernel⟩

private theorem part4n653 : Verified (leaf row4 321350 533490 908730) 1 51 2048 :=
  ⟨(.box 1 51 2048),by decide +kernel⟩

private theorem part4n654 : Verified (leaf row4 321350 533490 908730) 3 49 2048 :=
  ⟨(.split (.box 5 97 4096) (.box 5 99 4096) (.split (.box 13 193 8192) (.box 13 195 8192) (.box 15 193 8192) (.box 15 195 8192)) (.split (.box 13 197 8192) (.box 13 199 8192) (.box 15 197 8192) (.split (.box 29 397 16384) (.box 29 399 16384) (.box 31 397 16384) (.box 31 399 16384)))),by decide +kernel⟩

private theorem part4n656 : Verified (leaf row4 321350 533490 908730) 5 101 4096 :=
  ⟨(.box 5 101 4096),by decide +kernel⟩

private theorem part4n657 : Verified (leaf row4 321350 533490 908730) 5 103 4096 :=
  ⟨(.box 5 103 4096),by decide +kernel⟩

private theorem part4n659 : Verified (leaf row4 321350 533490 908730) 13 201 8192 :=
  ⟨(.split (.box 25 401 16384) (.box 25 403 16384) (.box 27 401 16384) (.box 27 403 16384)),by decide +kernel⟩

private theorem part4n660 : Verified (leaf row4 321350 533490 908730) 13 203 8192 :=
  ⟨(.split (.box 25 405 16384) (.box 25 407 16384) (.box 27 405 16384) (.box 27 407 16384)),by decide +kernel⟩

private theorem part4n661 : Verified (leaf row4 321350 533490 908730) 15 201 8192 :=
  ⟨(.split (.box 29 401 16384) (.box 29 403 16384) (.box 31 401 16384) (.box 31 403 16384)),by decide +kernel⟩

private theorem part4n662 : Verified (leaf row4 321350 533490 908730) 15 203 8192 :=
  ⟨(.split (.box 29 405 16384) (.split (.box 57 813 32768) (.box 57 815 32768) (.box 59 813 32768) (.box 59 815 32768)) (.box 31 405 16384) (.split (.box 61 813 32768) (.box 61 815 32768) (.box 63 813 32768) (.box 63 815 32768))),by decide +kernel⟩

private theorem part4n658 : Verified (leaf row4 321350 533490 908730) 7 101 4096 :=
  branch 7 101 4096 part4n659 part4n660 part4n661 part4n662

private theorem part4n664 : Verified (leaf row4 321350 533490 908730) 13 205 8192 :=
  ⟨(.split (.box 25 409 16384) (.box 25 411 16384) (.box 27 409 16384) (.box 27 411 16384)),by decide +kernel⟩

private theorem part4n665 : Verified (leaf row4 321350 533490 908730) 13 207 8192 :=
  ⟨(.split (.box 25 413 16384) (.box 25 415 16384) (.box 27 413 16384) (.box 27 415 16384)),by decide +kernel⟩

private theorem part4n667 : Verified (leaf row4 321350 533490 908730) 29 409 16384 :=
  ⟨(.split (.box 57 817 32768) (.box 57 819 32768) (.box 59 817 32768) (.box 59 819 32768)),by decide +kernel⟩

private theorem part4n668 : Verified (leaf row4 321350 533490 908730) 29 411 16384 :=
  ⟨(.split (.box 57 821 32768) (.box 57 823 32768) (.box 59 821 32768) (.box 59 823 32768)),by decide +kernel⟩

private theorem part4n669 : Verified (leaf row4 321350 533490 908730) 31 409 16384 :=
  ⟨(.split (.box 61 817 32768) (.box 61 819 32768) (.box 63 817 32768) (.box 63 819 32768)),by decide +kernel⟩

private theorem part4n670 : Verified (leaf row4 321350 533490 908730) 31 411 16384 :=
  ⟨(.split (.box 61 821 32768) (.box 61 823 32768) (.box 63 821 32768) (.box 63 823 32768)),by decide +kernel⟩

private theorem part4n666 : Verified (leaf row4 321350 533490 908730) 15 205 8192 :=
  branch 15 205 8192 part4n667 part4n668 part4n669 part4n670

private theorem part4n672 : Verified (leaf row4 321350 533490 908730) 29 413 16384 :=
  ⟨(.split (.box 57 825 32768) (.box 57 827 32768) (.box 59 825 32768) (.box 59 827 32768)),by decide +kernel⟩

private theorem part4n673 : Verified (leaf row4 321350 533490 908730) 29 415 16384 :=
  ⟨(.split (.box 57 829 32768) (.box 57 831 32768) (.split (.box 117 1657 65536) (.box 117 1659 65536) (.box 119 1657 65536) (.box 119 1659 65536)) (.split (.box 117 1661 65536) (.box 117 1663 65536) (.box 119 1661 65536) (.box 119 1663 65536))),by decide +kernel⟩

private theorem part4n674 : Verified (leaf row4 321350 533490 908730) 31 413 16384 :=
  ⟨(.split (.box 61 825 32768) (.box 61 827 32768) (.box 63 825 32768) (.box 63 827 32768)),by decide +kernel⟩

private theorem part4n675 : Verified (leaf row4 321350 533490 908730) 31 415 16384 :=
  ⟨(.split (.split (.box 121 1657 65536) (.box 121 1659 65536) (.box 123 1657 65536) (.box 123 1659 65536)) (.split (.box 121 1661 65536) (.box 121 1663 65536) (.box 123 1661 65536) (.box 123 1663 65536)) (.box 63 829 32768) (.box 63 831 32768)),by decide +kernel⟩

private theorem part4n671 : Verified (leaf row4 321350 533490 908730) 15 207 8192 :=
  branch 15 207 8192 part4n672 part4n673 part4n674 part4n675

private theorem part4n663 : Verified (leaf row4 321350 533490 908730) 7 103 4096 :=
  branch 7 103 4096 part4n664 part4n665 part4n666 part4n671

private theorem part4n655 : Verified (leaf row4 321350 533490 908730) 3 51 2048 :=
  branch 3 51 2048 part4n656 part4n657 part4n658 part4n663

private theorem part4n651 : Verified (leaf row4 321350 533490 908730) 1 25 1024 :=
  branch 1 25 1024 part4n652 part4n653 part4n654 part4n655

private theorem part4n677 : Verified (leaf row4 321350 533490 908730) 1 53 2048 :=
  ⟨(.box 1 53 2048),by decide +kernel⟩

private theorem part4n678 : Verified (leaf row4 321350 533490 908730) 1 55 2048 :=
  ⟨(.box 1 55 2048),by decide +kernel⟩

private theorem part4n680 : Verified (leaf row4 321350 533490 908730) 5 105 4096 :=
  ⟨(.box 5 105 4096),by decide +kernel⟩

private theorem part4n681 : Verified (leaf row4 321350 533490 908730) 5 107 4096 :=
  ⟨(.box 5 107 4096),by decide +kernel⟩

private theorem part4n683 : Verified (leaf row4 321350 533490 908730) 13 209 8192 :=
  ⟨(.split (.box 25 417 16384) (.box 25 419 16384) (.box 27 417 16384) (.box 27 419 16384)),by decide +kernel⟩

private theorem part4n684 : Verified (leaf row4 321350 533490 908730) 13 211 8192 :=
  ⟨(.split (.box 25 421 16384) (.box 25 423 16384) (.box 27 421 16384) (.box 27 423 16384)),by decide +kernel⟩

private theorem part4n687 : Verified (leaf row4 321350 533490 908730) 57 833 32768 :=
  ⟨(.split (.box 113 1665 65536) (.box 113 1667 65536) (.box 115 1665 65536) (.box 115 1667 65536)),by decide +kernel⟩

private theorem part4n688 : Verified (leaf row4 321350 533490 908730) 57 835 32768 :=
  ⟨(.split (.box 113 1669 65536) (.box 113 1671 65536) (.box 115 1669 65536) (.box 115 1671 65536)),by decide +kernel⟩

private theorem part4n689 : Verified (leaf row4 321350 533490 908730) 59 833 32768 :=
  ⟨(.split (.box 117 1665 65536) (.split (.box 233 3333 131072) (.box 233 3335 131072) (.box 235 3333 131072) (.box 235 3335 131072)) (.box 119 1665 65536) (.split (.box 237 3333 131072) (.box 237 3335 131072) (.box 239 3333 131072) (.box 239 3335 131072))),by decide +kernel⟩

private theorem part4n691 : Verified (leaf row4 321350 533490 908730) 117 1669 65536 :=
  ⟨(.split (.box 233 3337 131072) (.box 233 3339 131072) (.box 235 3337 131072) (.box 235 3339 131072)),by decide +kernel⟩

private theorem part4n692 : Verified (leaf row4 321350 533490 908730) 117 1671 65536 :=
  ⟨(.split (.box 233 3341 131072) (.box 233 3343 131072) (.box 235 3341 131072) (.box 235 3343 131072)),by decide +kernel⟩

private theorem part4n693 : Verified (leaf row4 321350 533490 908730) 119 1669 65536 :=
  ⟨(.split (.box 237 3337 131072) (.box 237 3339 131072) (.box 239 3337 131072) (.box 239 3339 131072)),by decide +kernel⟩

private theorem part4n694 : Verified (leaf row4 321350 533490 908730) 119 1671 65536 :=
  ⟨(.split (.box 237 3341 131072) (.box 237 3343 131072) (.box 239 3341 131072) (.box 239 3343 131072)),by decide +kernel⟩

private theorem part4n690 : Verified (leaf row4 321350 533490 908730) 59 835 32768 :=
  branch 59 835 32768 part4n691 part4n692 part4n693 part4n694

private theorem part4n686 : Verified (leaf row4 321350 533490 908730) 29 417 16384 :=
  branch 29 417 16384 part4n687 part4n688 part4n689 part4n690

private theorem part4n696 : Verified (leaf row4 321350 533490 908730) 57 837 32768 :=
  ⟨(.split (.box 113 1673 65536) (.box 113 1675 65536) (.box 115 1673 65536) (.box 115 1675 65536)),by decide +kernel⟩

private theorem part4n697 : Verified (leaf row4 321350 533490 908730) 57 839 32768 :=
  ⟨(.split (.box 113 1677 65536) (.box 113 1679 65536) (.box 115 1677 65536) (.box 115 1679 65536)),by decide +kernel⟩

private theorem part4n699 : Verified (leaf row4 321350 533490 908730) 117 1673 65536 :=
  ⟨(.split (.box 233 3345 131072) (.box 233 3347 131072) (.box 235 3345 131072) (.box 235 3347 131072)),by decide +kernel⟩

private theorem part4n700 : Verified (leaf row4 321350 533490 908730) 117 1675 65536 :=
  ⟨(.split (.box 233 3349 131072) (.box 233 3351 131072) (.split (.box 469 6697 262144) (.box 469 6699 262144) (.box 471 6697 262144) (.box 471 6699 262144)) (.split (.box 469 6701 262144) (.box 469 6703 262144) (.box 471 6701 262144) (.box 471 6703 262144))),by decide +kernel⟩

private theorem part4n701 : Verified (leaf row4 321350 533490 908730) 119 1673 65536 :=
  ⟨(.split (.box 237 3345 131072) (.box 237 3347 131072) (.box 239 3345 131072) (.box 239 3347 131072)),by decide +kernel⟩

private theorem part4n702 : Verified (leaf row4 321350 533490 908730) 119 1675 65536 :=
  ⟨(.split (.split (.box 473 6697 262144) (.box 473 6699 262144) (.box 475 6697 262144) (.box 475 6699 262144)) (.split (.box 473 6701 262144) (.box 473 6703 262144) (.box 475 6701 262144) (.box 475 6703 262144)) (.box 239 3349 131072) (.box 239 3351 131072)),by decide +kernel⟩

private theorem part4n698 : Verified (leaf row4 321350 533490 908730) 59 837 32768 :=
  branch 59 837 32768 part4n699 part4n700 part4n701 part4n702

private theorem part4n704 : Verified (leaf row4 321350 533490 908730) 117 1677 65536 :=
  ⟨(.split (.box 233 3353 131072) (.box 233 3355 131072) (.split (.box 469 6705 262144) (.box 469 6707 262144) (.box 471 6705 262144) (.box 471 6707 262144)) (.split (.box 469 6709 262144) (.box 469 6711 262144) (.box 471 6709 262144) (.box 471 6711 262144))),by decide +kernel⟩

private theorem part4n705 : Verified (leaf row4 321350 533490 908730) 117 1679 65536 :=
  ⟨(.split (.box 233 3357 131072) (.box 233 3359 131072) (.split (.box 469 6713 262144) (.box 469 6715 262144) (.box 471 6713 262144) (.box 471 6715 262144)) (.split (.box 469 6717 262144) (.box 469 6719 262144) (.box 471 6717 262144) (.box 471 6719 262144))),by decide +kernel⟩

private theorem part4n706 : Verified (leaf row4 321350 533490 908730) 119 1677 65536 :=
  ⟨(.split (.split (.box 473 6705 262144) (.box 473 6707 262144) (.box 475 6705 262144) (.box 475 6707 262144)) (.split (.box 473 6709 262144) (.box 473 6711 262144) (.box 475 6709 262144) (.box 475 6711 262144)) (.box 239 3353 131072) (.box 239 3355 131072)),by decide +kernel⟩

private theorem part4n707 : Verified (leaf row4 321350 533490 908730) 119 1679 65536 :=
  ⟨(.split (.split (.box 473 6713 262144) (.box 473 6715 262144) (.box 475 6713 262144) (.box 475 6715 262144)) (.split (.box 473 6717 262144) (.box 473 6719 262144) (.box 475 6717 262144) (.box 475 6719 262144)) (.box 239 3357 131072) (.box 239 3359 131072)),by decide +kernel⟩

private theorem part4n703 : Verified (leaf row4 321350 533490 908730) 59 839 32768 :=
  branch 59 839 32768 part4n704 part4n705 part4n706 part4n707

private theorem part4n695 : Verified (leaf row4 321350 533490 908730) 29 419 16384 :=
  branch 29 419 16384 part4n696 part4n697 part4n698 part4n703

private theorem part4n708 : Verified (leaf row4 321350 533490 908730) 31 417 16384 :=
  ⟨(.split (.split (.box 121 1665 65536) (.box 121 1667 65536) (.box 123 1665 65536) (.box 123 1667 65536)) (.split (.box 121 1669 65536) (.box 121 1671 65536) (.box 123 1669 65536) (.box 123 1671 65536)) (.box 63 833 32768) (.box 63 835 32768)),by decide +kernel⟩

private theorem part4n709 : Verified (leaf row4 321350 533490 908730) 31 419 16384 :=
  ⟨(.split (.split (.box 121 1673 65536) (.box 121 1675 65536) (.box 123 1673 65536) (.box 123 1675 65536)) (.split (.box 121 1677 65536) (.box 121 1679 65536) (.box 123 1677 65536) (.box 123 1679 65536)) (.box 63 837 32768) (.box 63 839 32768)),by decide +kernel⟩

private theorem part4n685 : Verified (leaf row4 321350 533490 908730) 15 209 8192 :=
  branch 15 209 8192 part4n686 part4n695 part4n708 part4n709

private theorem part4n712 : Verified (leaf row4 321350 533490 908730) 57 841 32768 :=
  ⟨(.split (.box 113 1681 65536) (.box 113 1683 65536) (.box 115 1681 65536) (.box 115 1683 65536)),by decide +kernel⟩

private theorem part4n713 : Verified (leaf row4 321350 533490 908730) 57 843 32768 :=
  ⟨(.split (.box 113 1685 65536) (.box 113 1687 65536) (.box 115 1685 65536) (.box 115 1687 65536)),by decide +kernel⟩

private theorem part4n715 : Verified (leaf row4 321350 533490 908730) 117 1681 65536 :=
  ⟨(.split (.box 233 3361 131072) (.box 233 3363 131072) (.split (.box 469 6721 262144) (.box 469 6723 262144) (.box 471 6721 262144) (.box 471 6723 262144)) (.split (.box 469 6725 262144) (.box 469 6727 262144) (.box 471 6725 262144) (.box 471 6727 262144))),by decide +kernel⟩

private theorem part4n716 : Verified (leaf row4 321350 533490 908730) 117 1683 65536 :=
  ⟨(.split (.box 233 3365 131072) (.box 233 3367 131072) (.split (.box 469 6729 262144) (.box 469 6731 262144) (.box 471 6729 262144) (.box 471 6731 262144)) (.box 235 3367 131072)),by decide +kernel⟩

private theorem part4n717 : Verified (leaf row4 321350 533490 908730) 119 1681 65536 :=
  ⟨(.split (.split (.box 473 6721 262144) (.box 473 6723 262144) (.box 475 6721 262144) (.box 475 6723 262144)) (.split (.box 473 6725 262144) (.box 473 6727 262144) (.box 475 6725 262144) (.box 475 6727 262144)) (.box 239 3361 131072) (.box 239 3363 131072)),by decide +kernel⟩

private theorem part4n718 : Verified (leaf row4 321350 533490 908730) 119 1683 65536 :=
  ⟨(.split (.split (.box 473 6729 262144) (.box 473 6731 262144) (.box 475 6729 262144) (.box 475 6731 262144)) (.box 237 3367 131072) (.box 239 3365 131072) (.box 239 3367 131072)),by decide +kernel⟩

private theorem part4n714 : Verified (leaf row4 321350 533490 908730) 59 841 32768 :=
  branch 59 841 32768 part4n715 part4n716 part4n717 part4n718

private theorem part4n720 : Verified (leaf row4 321350 533490 908730) 117 1685 65536 :=
  ⟨(.split (.box 233 3369 131072) (.box 233 3371 131072) (.box 235 3369 131072) (.box 235 3371 131072)),by decide +kernel⟩

private theorem part4n721 : Verified (leaf row4 321350 533490 908730) 117 1687 65536 :=
  ⟨(.split (.box 233 3373 131072) (.box 233 3375 131072) (.box 235 3373 131072) (.box 235 3375 131072)),by decide +kernel⟩

private theorem part4n722 : Verified (leaf row4 321350 533490 908730) 119 1685 65536 :=
  ⟨(.split (.box 237 3369 131072) (.box 237 3371 131072) (.box 239 3369 131072) (.box 239 3371 131072)),by decide +kernel⟩

private theorem part4n723 : Verified (leaf row4 321350 533490 908730) 119 1687 65536 :=
  ⟨(.split (.box 237 3373 131072) (.box 237 3375 131072) (.box 239 3373 131072) (.box 239 3375 131072)),by decide +kernel⟩

private theorem part4n719 : Verified (leaf row4 321350 533490 908730) 59 843 32768 :=
  branch 59 843 32768 part4n720 part4n721 part4n722 part4n723

private theorem part4n711 : Verified (leaf row4 321350 533490 908730) 29 421 16384 :=
  branch 29 421 16384 part4n712 part4n713 part4n714 part4n719

private theorem part4n725 : Verified (leaf row4 321350 533490 908730) 57 845 32768 :=
  ⟨(.split (.box 113 1689 65536) (.box 113 1691 65536) (.box 115 1689 65536) (.box 115 1691 65536)),by decide +kernel⟩

private theorem part4n726 : Verified (leaf row4 321350 533490 908730) 57 847 32768 :=
  ⟨(.split (.box 113 1693 65536) (.box 113 1695 65536) (.box 115 1693 65536) (.box 115 1695 65536)),by decide +kernel⟩

private theorem part4n728 : Verified (leaf row4 321350 533490 908730) 117 1689 65536 :=
  ⟨(.split (.box 233 3377 131072) (.box 233 3379 131072) (.box 235 3377 131072) (.box 235 3379 131072)),by decide +kernel⟩

private theorem part4n729 : Verified (leaf row4 321350 533490 908730) 117 1691 65536 :=
  ⟨(.split (.box 233 3381 131072) (.box 233 3383 131072) (.box 235 3381 131072) (.box 235 3383 131072)),by decide +kernel⟩

private theorem part4n730 : Verified (leaf row4 321350 533490 908730) 119 1689 65536 :=
  ⟨(.split (.box 237 3377 131072) (.box 237 3379 131072) (.box 239 3377 131072) (.box 239 3379 131072)),by decide +kernel⟩

private theorem part4n731 : Verified (leaf row4 321350 533490 908730) 119 1691 65536 :=
  ⟨(.split (.box 237 3381 131072) (.box 237 3383 131072) (.box 239 3381 131072) (.box 239 3383 131072)),by decide +kernel⟩

private theorem part4n727 : Verified (leaf row4 321350 533490 908730) 59 845 32768 :=
  branch 59 845 32768 part4n728 part4n729 part4n730 part4n731

private theorem part4n732 : Verified (leaf row4 321350 533490 908730) 59 847 32768 :=
  ⟨(.split (.box 117 1693 65536) (.box 117 1695 65536) (.box 119 1693 65536) (.box 119 1695 65536)),by decide +kernel⟩

private theorem part4n724 : Verified (leaf row4 321350 533490 908730) 29 423 16384 :=
  branch 29 423 16384 part4n725 part4n726 part4n727 part4n732

private theorem part4n733 : Verified (leaf row4 321350 533490 908730) 31 421 16384 :=
  ⟨(.split (.split (.box 121 1681 65536) (.box 121 1683 65536) (.box 123 1681 65536) (.box 123 1683 65536)) (.split (.box 121 1685 65536) (.box 121 1687 65536) (.box 123 1685 65536) (.box 123 1687 65536)) (.box 63 841 32768) (.box 63 843 32768)),by decide +kernel⟩

private theorem part4n734 : Verified (leaf row4 321350 533490 908730) 31 423 16384 :=
  ⟨(.split (.split (.box 121 1689 65536) (.box 121 1691 65536) (.box 123 1689 65536) (.box 123 1691 65536)) (.split (.box 121 1693 65536) (.box 121 1695 65536) (.box 123 1693 65536) (.box 123 1695 65536)) (.box 63 845 32768) (.box 63 847 32768)),by decide +kernel⟩

private theorem part4n710 : Verified (leaf row4 321350 533490 908730) 15 211 8192 :=
  branch 15 211 8192 part4n711 part4n724 part4n733 part4n734

private theorem part4n682 : Verified (leaf row4 321350 533490 908730) 7 105 4096 :=
  branch 7 105 4096 part4n683 part4n684 part4n685 part4n710

private theorem part4n736 : Verified (leaf row4 321350 533490 908730) 13 213 8192 :=
  ⟨(.split (.box 25 425 16384) (.box 25 427 16384) (.box 27 425 16384) (.box 27 427 16384)),by decide +kernel⟩

private theorem part4n737 : Verified (leaf row4 321350 533490 908730) 13 215 8192 :=
  ⟨(.split (.box 25 429 16384) (.box 25 431 16384) (.box 27 429 16384) (.box 27 431 16384)),by decide +kernel⟩

private theorem part4n739 : Verified (leaf row4 321350 533490 908730) 29 425 16384 :=
  ⟨(.split (.box 57 849 32768) (.box 57 851 32768) (.split (.box 117 1697 65536) (.box 117 1699 65536) (.box 119 1697 65536) (.box 119 1699 65536)) (.box 59 851 32768)),by decide +kernel⟩

private theorem part4n740 : Verified (leaf row4 321350 533490 908730) 29 427 16384 :=
  ⟨(.split (.box 57 853 32768) (.box 57 855 32768) (.box 59 853 32768) (.box 59 855 32768)),by decide +kernel⟩

private theorem part4n741 : Verified (leaf row4 321350 533490 908730) 31 425 16384 :=
  ⟨(.split (.split (.box 121 1697 65536) (.box 121 1699 65536) (.box 123 1697 65536) (.box 123 1699 65536)) (.box 61 851 32768) (.box 63 849 32768) (.box 63 851 32768)),by decide +kernel⟩

private theorem part4n742 : Verified (leaf row4 321350 533490 908730) 31 427 16384 :=
  ⟨(.split (.box 61 853 32768) (.box 61 855 32768) (.box 63 853 32768) (.box 63 855 32768)),by decide +kernel⟩

private theorem part4n738 : Verified (leaf row4 321350 533490 908730) 15 213 8192 :=
  branch 15 213 8192 part4n739 part4n740 part4n741 part4n742

private theorem part4n744 : Verified (leaf row4 321350 533490 908730) 29 429 16384 :=
  ⟨(.split (.box 57 857 32768) (.box 57 859 32768) (.box 59 857 32768) (.box 59 859 32768)),by decide +kernel⟩

private theorem part4n745 : Verified (leaf row4 321350 533490 908730) 29 431 16384 :=
  ⟨(.split (.box 57 861 32768) (.box 57 863 32768) (.box 59 861 32768) (.box 59 863 32768)),by decide +kernel⟩

private theorem part4n746 : Verified (leaf row4 321350 533490 908730) 31 429 16384 :=
  ⟨(.split (.box 61 857 32768) (.box 61 859 32768) (.box 63 857 32768) (.box 63 859 32768)),by decide +kernel⟩

private theorem part4n747 : Verified (leaf row4 321350 533490 908730) 31 431 16384 :=
  ⟨(.split (.box 61 861 32768) (.box 61 863 32768) (.box 63 861 32768) (.box 63 863 32768)),by decide +kernel⟩

private theorem part4n743 : Verified (leaf row4 321350 533490 908730) 15 215 8192 :=
  branch 15 215 8192 part4n744 part4n745 part4n746 part4n747

private theorem part4n735 : Verified (leaf row4 321350 533490 908730) 7 107 4096 :=
  branch 7 107 4096 part4n736 part4n737 part4n738 part4n743

private theorem part4n679 : Verified (leaf row4 321350 533490 908730) 3 53 2048 :=
  branch 3 53 2048 part4n680 part4n681 part4n682 part4n735

private theorem part4n749 : Verified (leaf row4 321350 533490 908730) 5 109 4096 :=
  ⟨(.box 5 109 4096),by decide +kernel⟩

private theorem part4n750 : Verified (leaf row4 321350 533490 908730) 5 111 4096 :=
  ⟨(.box 5 111 4096),by decide +kernel⟩

private theorem part4n752 : Verified (leaf row4 321350 533490 908730) 13 217 8192 :=
  ⟨(.split (.box 25 433 16384) (.box 25 435 16384) (.box 27 433 16384) (.box 27 435 16384)),by decide +kernel⟩

private theorem part4n753 : Verified (leaf row4 321350 533490 908730) 13 219 8192 :=
  ⟨(.split (.box 25 437 16384) (.box 25 439 16384) (.box 27 437 16384) (.box 27 439 16384)),by decide +kernel⟩

private theorem part4n754 : Verified (leaf row4 321350 533490 908730) 15 217 8192 :=
  ⟨(.split (.box 29 433 16384) (.box 29 435 16384) (.box 31 433 16384) (.box 31 435 16384)),by decide +kernel⟩

private theorem part4n755 : Verified (leaf row4 321350 533490 908730) 15 219 8192 :=
  ⟨(.split (.box 29 437 16384) (.box 29 439 16384) (.box 31 437 16384) (.box 31 439 16384)),by decide +kernel⟩

private theorem part4n751 : Verified (leaf row4 321350 533490 908730) 7 109 4096 :=
  branch 7 109 4096 part4n752 part4n753 part4n754 part4n755

private theorem part4n756 : Verified (leaf row4 321350 533490 908730) 7 111 4096 :=
  ⟨(.split (.split (.box 25 441 16384) (.box 25 443 16384) (.box 27 441 16384) (.box 27 443 16384)) (.box 13 223 8192) (.split (.box 29 441 16384) (.box 29 443 16384) (.box 31 441 16384) (.box 31 443 16384)) (.box 15 223 8192)),by decide +kernel⟩

private theorem part4n748 : Verified (leaf row4 321350 533490 908730) 3 55 2048 :=
  branch 3 55 2048 part4n749 part4n750 part4n751 part4n756

private theorem part4n676 : Verified (leaf row4 321350 533490 908730) 1 27 1024 :=
  branch 1 27 1024 part4n677 part4n678 part4n679 part4n748

private theorem part4n758 : Verified (leaf row4 321350 533490 908730) 5 49 2048 :=
  ⟨(.split (.split (.box 17 193 8192) (.box 17 195 8192) (.box 19 193 8192) (.box 19 195 8192)) (.split (.box 17 197 8192) (.box 17 199 8192) (.box 19 197 8192) (.box 19 199 8192)) (.box 11 97 4096) (.box 11 99 4096)),by decide +kernel⟩

private theorem part4n760 : Verified (leaf row4 321350 533490 908730) 9 101 4096 :=
  ⟨(.split (.box 17 201 8192) (.split (.box 33 405 16384) (.box 33 407 16384) (.box 35 405 16384) (.box 35 407 16384)) (.box 19 201 8192) (.box 19 203 8192)),by decide +kernel⟩

private theorem part4n761 : Verified (leaf row4 321350 533490 908730) 9 103 4096 :=
  ⟨(.split (.split (.box 33 409 16384) (.box 33 411 16384) (.box 35 409 16384) (.box 35 411 16384)) (.split (.box 33 413 16384) (.box 33 415 16384) (.box 35 413 16384) (.box 35 415 16384)) (.box 19 205 8192) (.box 19 207 8192)),by decide +kernel⟩

private theorem part4n762 : Verified (leaf row4 321350 533490 908730) 11 101 4096 :=
  ⟨(.box 11 101 4096),by decide +kernel⟩

private theorem part4n763 : Verified (leaf row4 321350 533490 908730) 11 103 4096 :=
  ⟨(.box 11 103 4096),by decide +kernel⟩

private theorem part4n759 : Verified (leaf row4 321350 533490 908730) 5 51 2048 :=
  branch 5 51 2048 part4n760 part4n761 part4n762 part4n763

private theorem part4n764 : Verified (leaf row4 321350 533490 908730) 7 49 2048 :=
  ⟨(.box 7 49 2048),by decide +kernel⟩

private theorem part4n765 : Verified (leaf row4 321350 533490 908730) 7 51 2048 :=
  ⟨(.box 7 51 2048),by decide +kernel⟩

private theorem part4n757 : Verified (leaf row4 321350 533490 908730) 3 25 1024 :=
  branch 3 25 1024 part4n758 part4n759 part4n764 part4n765

private theorem part4n768 : Verified (leaf row4 321350 533490 908730) 9 105 4096 :=
  ⟨(.split (.split (.box 33 417 16384) (.box 33 419 16384) (.box 35 417 16384) (.box 35 419 16384)) (.split (.box 33 421 16384) (.box 33 423 16384) (.box 35 421 16384) (.box 35 423 16384)) (.box 19 209 8192) (.box 19 211 8192)),by decide +kernel⟩

private theorem part4n769 : Verified (leaf row4 321350 533490 908730) 9 107 4096 :=
  ⟨(.split (.split (.box 33 425 16384) (.box 33 427 16384) (.box 35 425 16384) (.box 35 427 16384)) (.split (.box 33 429 16384) (.box 33 431 16384) (.box 35 429 16384) (.box 35 431 16384)) (.box 19 213 8192) (.box 19 215 8192)),by decide +kernel⟩

private theorem part4n770 : Verified (leaf row4 321350 533490 908730) 11 105 4096 :=
  ⟨(.box 11 105 4096),by decide +kernel⟩

private theorem part4n771 : Verified (leaf row4 321350 533490 908730) 11 107 4096 :=
  ⟨(.box 11 107 4096),by decide +kernel⟩

private theorem part4n767 : Verified (leaf row4 321350 533490 908730) 5 53 2048 :=
  branch 5 53 2048 part4n768 part4n769 part4n770 part4n771

private theorem part4n772 : Verified (leaf row4 321350 533490 908730) 5 55 2048 :=
  ⟨(.split (.split (.split (.box 33 433 16384) (.box 33 435 16384) (.box 35 433 16384) (.box 35 435 16384)) (.box 17 219 8192) (.box 19 217 8192) (.box 19 219 8192)) (.split (.box 17 221 8192) (.box 17 223 8192) (.box 19 221 8192) (.box 19 223 8192)) (.box 11 109 4096) (.box 11 111 4096)),by decide +kernel⟩

private theorem part4n773 : Verified (leaf row4 321350 533490 908730) 7 53 2048 :=
  ⟨(.box 7 53 2048),by decide +kernel⟩

private theorem part4n774 : Verified (leaf row4 321350 533490 908730) 7 55 2048 :=
  ⟨(.box 7 55 2048),by decide +kernel⟩

private theorem part4n766 : Verified (leaf row4 321350 533490 908730) 3 27 1024 :=
  branch 3 27 1024 part4n767 part4n772 part4n773 part4n774

private theorem part4n650 : Verified (leaf row4 321350 533490 908730) 1 13 512 :=
  branch 1 13 512 part4n651 part4n676 part4n757 part4n766

private theorem part4n777 : Verified (leaf row4 321350 533490 908730) 1 57 2048 :=
  ⟨(.box 1 57 2048),by decide +kernel⟩

private theorem part4n778 : Verified (leaf row4 321350 533490 908730) 1 59 2048 :=
  ⟨(.box 1 59 2048),by decide +kernel⟩

private theorem part4n779 : Verified (leaf row4 321350 533490 908730) 3 57 2048 :=
  ⟨(.split (.box 5 113 4096) (.box 5 115 4096) (.split (.box 13 225 8192) (.box 13 227 8192) (.box 15 225 8192) (.box 15 227 8192)) (.split (.box 13 229 8192) (.box 13 231 8192) (.box 15 229 8192) (.box 15 231 8192))),by decide +kernel⟩

private theorem part4n780 : Verified (leaf row4 321350 533490 908730) 3 59 2048 :=
  ⟨(.split (.box 5 117 4096) (.box 5 119 4096) (.box 7 117 4096) (.box 7 119 4096)),by decide +kernel⟩

private theorem part4n776 : Verified (leaf row4 321350 533490 908730) 1 29 1024 :=
  branch 1 29 1024 part4n777 part4n778 part4n779 part4n780

private theorem part4n781 : Verified (leaf row4 321350 533490 908730) 1 31 1024 :=
  ⟨(.split (.box 1 61 2048) (.box 1 63 2048) (.split (.box 5 121 4096) (.box 5 123 4096) (.box 7 121 4096) (.box 7 123 4096)) (.split (.box 5 125 4096) (.box 5 127 4096) (.box 7 125 4096) (.box 7 127 4096))),by decide +kernel⟩

private theorem part4n783 : Verified (leaf row4 321350 533490 908730) 5 57 2048 :=
  ⟨(.split (.split (.box 17 225 8192) (.box 17 227 8192) (.box 19 225 8192) (.box 19 227 8192)) (.split (.box 17 229 8192) (.box 17 231 8192) (.box 19 229 8192) (.box 19 231 8192)) (.box 11 113 4096) (.box 11 115 4096)),by decide +kernel⟩

private theorem part4n784 : Verified (leaf row4 321350 533490 908730) 5 59 2048 :=
  ⟨(.split (.split (.box 17 233 8192) (.box 17 235 8192) (.box 19 233 8192) (.box 19 235 8192)) (.box 9 119 4096) (.box 11 117 4096) (.box 11 119 4096)),by decide +kernel⟩

private theorem part4n785 : Verified (leaf row4 321350 533490 908730) 7 57 2048 :=
  ⟨(.box 7 57 2048),by decide +kernel⟩

private theorem part4n786 : Verified (leaf row4 321350 533490 908730) 7 59 2048 :=
  ⟨(.box 7 59 2048),by decide +kernel⟩

private theorem part4n782 : Verified (leaf row4 321350 533490 908730) 3 29 1024 :=
  branch 3 29 1024 part4n783 part4n784 part4n785 part4n786

private theorem part4n787 : Verified (leaf row4 321350 533490 908730) 3 31 1024 :=
  ⟨(.split (.split (.box 9 121 4096) (.box 9 123 4096) (.box 11 121 4096) (.box 11 123 4096)) (.split (.box 9 125 4096) (.box 9 127 4096) (.box 11 125 4096) (.box 11 127 4096)) (.box 7 61 2048) (.box 7 63 2048)),by decide +kernel⟩

private theorem part4n775 : Verified (leaf row4 321350 533490 908730) 1 15 512 :=
  branch 1 15 512 part4n776 part4n781 part4n782 part4n787

private theorem part4n788 : Verified (leaf row4 321350 533490 908730) 3 13 512 :=
  ⟨(.split (.split (.box 9 49 2048) (.box 9 51 2048) (.box 11 49 2048) (.box 11 51 2048)) (.split (.box 9 53 2048) (.box 9 55 2048) (.box 11 53 2048) (.box 11 55 2048)) (.box 7 25 1024) (.box 7 27 1024)),by decide +kernel⟩

private theorem part4n789 : Verified (leaf row4 321350 533490 908730) 3 15 512 :=
  ⟨(.split (.split (.box 9 57 2048) (.box 9 59 2048) (.box 11 57 2048) (.box 11 59 2048)) (.split (.box 9 61 2048) (.box 9 63 2048) (.box 11 61 2048) (.box 11 63 2048)) (.box 7 29 1024) (.box 7 31 1024)),by decide +kernel⟩

private theorem part4n649 : Verified (leaf row4 321350 533490 908730) 1 7 256 :=
  branch 1 7 256 part4n650 part4n775 part4n788 part4n789

private theorem part4n790 : Verified (leaf row4 321350 533490 908730) 3 5 256 :=
  ⟨(.split (.box 5 9 512) (.box 5 11 512) (.box 7 9 512) (.box 7 11 512)),by decide +kernel⟩

private theorem part4n791 : Verified (leaf row4 321350 533490 908730) 3 7 256 :=
  ⟨(.split (.box 5 13 512) (.box 5 15 512) (.box 7 13 512) (.box 7 15 512)),by decide +kernel⟩

private theorem part4n627 : Verified (leaf row4 321350 533490 908730) 1 3 128 :=
  branch 1 3 128 part4n628 part4n649 part4n790 part4n791

private theorem part4n792 : Verified (leaf row4 321350 533490 908730) 3 1 128 :=
  ⟨(.split (.box 5 1 256) (.split (.box 9 5 512) (.box 9 7 512) (.box 11 5 512) (.box 11 7 512)) (.box 7 1 256) (.box 7 3 256)),by decide +kernel⟩

private theorem part4n793 : Verified (leaf row4 321350 533490 908730) 3 3 128 :=
  ⟨(.split (.split (.box 9 9 512) (.box 9 11 512) (.box 11 9 512) (.box 11 11 512)) (.box 5 7 256) (.box 7 5 256) (.box 7 7 256)),by decide +kernel⟩

private theorem part4n565 : Verified (leaf row4 321350 533490 908730) 1 1 64 :=
  branch 1 1 64 part4n566 part4n627 part4n792 part4n793

private theorem part4n798 : Verified (leaf row4 321350 533490 908730) 1 33 1024 :=
  ⟨(.split (.box 1 65 2048) (.box 1 67 2048) (.box 3 65 2048) (.box 3 67 2048)),by decide +kernel⟩

private theorem part4n799 : Verified (leaf row4 321350 533490 908730) 1 35 1024 :=
  ⟨(.split (.box 1 69 2048) (.box 1 71 2048) (.box 3 69 2048) (.box 3 71 2048)),by decide +kernel⟩

private theorem part4n800 : Verified (leaf row4 321350 533490 908730) 3 33 1024 :=
  ⟨(.split (.split (.box 9 129 4096) (.box 9 131 4096) (.box 11 129 4096) (.box 11 131 4096)) (.split (.box 9 133 4096) (.box 9 135 4096) (.box 11 133 4096) (.box 11 135 4096)) (.box 7 65 2048) (.box 7 67 2048)),by decide +kernel⟩

private theorem part4n801 : Verified (leaf row4 321350 533490 908730) 3 35 1024 :=
  ⟨(.split (.box 5 69 2048) (.box 5 71 2048) (.box 7 69 2048) (.box 7 71 2048)),by decide +kernel⟩

private theorem part4n797 : Verified (leaf row4 321350 533490 908730) 1 17 512 :=
  branch 1 17 512 part4n798 part4n799 part4n800 part4n801

private theorem part4n802 : Verified (leaf row4 321350 533490 908730) 1 19 512 :=
  ⟨(.split (.split (.box 1 73 2048) (.box 1 75 2048) (.box 3 73 2048) (.box 3 75 2048)) (.box 1 39 1024) (.split (.box 5 73 2048) (.box 5 75 2048) (.box 7 73 2048) (.box 7 75 2048)) (.split (.box 5 77 2048) (.box 5 79 2048) (.box 7 77 2048) (.box 7 79 2048))),by decide +kernel⟩

private theorem part4n803 : Verified (leaf row4 321350 533490 908730) 3 17 512 :=
  ⟨(.split (.split (.box 9 65 2048) (.box 9 67 2048) (.box 11 65 2048) (.box 11 67 2048)) (.split (.box 9 69 2048) (.box 9 71 2048) (.box 11 69 2048) (.box 11 71 2048)) (.box 7 33 1024) (.box 7 35 1024)),by decide +kernel⟩

private theorem part4n804 : Verified (leaf row4 321350 533490 908730) 3 19 512 :=
  ⟨(.split (.box 5 37 1024) (.box 5 39 1024) (.box 7 37 1024) (.box 7 39 1024)),by decide +kernel⟩

private theorem part4n796 : Verified (leaf row4 321350 533490 908730) 1 9 256 :=
  branch 1 9 256 part4n797 part4n802 part4n803 part4n804

private theorem part4n806 : Verified (leaf row4 321350 533490 908730) 1 21 512 :=
  ⟨(.split (.box 1 41 1024) (.box 1 43 1024) (.split (.box 5 81 2048) (.box 5 83 2048) (.box 7 81 2048) (.box 7 83 2048)) (.split (.box 5 85 2048) (.box 5 87 2048) (.box 7 85 2048) (.box 7 87 2048))),by decide +kernel⟩

private theorem part4n807 : Verified (leaf row4 321350 533490 908730) 1 23 512 :=
  ⟨(.split (.box 1 45 1024) (.box 1 47 1024) (.split (.box 5 89 2048) (.box 5 91 2048) (.box 7 89 2048) (.box 7 91 2048)) (.box 3 47 1024)),by decide +kernel⟩

private theorem part4n808 : Verified (leaf row4 321350 533490 908730) 3 21 512 :=
  ⟨(.split (.box 5 41 1024) (.box 5 43 1024) (.box 7 41 1024) (.box 7 43 1024)),by decide +kernel⟩

private theorem part4n809 : Verified (leaf row4 321350 533490 908730) 3 23 512 :=
  ⟨(.split (.box 5 45 1024) (.box 5 47 1024) (.box 7 45 1024) (.box 7 47 1024)),by decide +kernel⟩

private theorem part4n805 : Verified (leaf row4 321350 533490 908730) 1 11 256 :=
  branch 1 11 256 part4n806 part4n807 part4n808 part4n809

private theorem part4n810 : Verified (leaf row4 321350 533490 908730) 3 9 256 :=
  ⟨(.split (.box 5 17 512) (.box 5 19 512) (.box 7 17 512) (.box 7 19 512)),by decide +kernel⟩

private theorem part4n811 : Verified (leaf row4 321350 533490 908730) 3 11 256 :=
  ⟨(.box 3 11 256),by decide +kernel⟩

private theorem part4n795 : Verified (leaf row4 321350 533490 908730) 1 5 128 :=
  branch 1 5 128 part4n796 part4n805 part4n810 part4n811

private theorem part4n813 : Verified (leaf row4 321350 533490 908730) 1 13 256 :=
  ⟨(.split (.split (.box 1 49 1024) (.box 1 51 1024) (.box 3 49 1024) (.box 3 51 1024)) (.split (.box 1 53 1024) (.box 1 55 1024) (.box 3 53 1024) (.box 3 55 1024)) (.split (.box 5 49 1024) (.box 5 51 1024) (.box 7 49 1024) (.box 7 51 1024)) (.box 3 27 512)),by decide +kernel⟩

private theorem part4n814 : Verified (leaf row4 321350 533490 908730) 1 15 256 :=
  ⟨(.split (.split (.box 1 57 1024) (.box 1 59 1024) (.box 3 57 1024) (.box 3 59 1024)) (.split (.box 1 61 1024) (.box 1 63 1024) (.box 3 61 1024) (.box 3 63 1024)) (.box 3 29 512) (.box 3 31 512)),by decide +kernel⟩

private theorem part4n815 : Verified (leaf row4 321350 533490 908730) 3 13 256 :=
  ⟨(.box 3 13 256),by decide +kernel⟩

private theorem part4n816 : Verified (leaf row4 321350 533490 908730) 3 15 256 :=
  ⟨(.box 3 15 256),by decide +kernel⟩

private theorem part4n812 : Verified (leaf row4 321350 533490 908730) 1 7 128 :=
  branch 1 7 128 part4n813 part4n814 part4n815 part4n816

private theorem part4n817 : Verified (leaf row4 321350 533490 908730) 3 5 128 :=
  ⟨(.box 3 5 128),by decide +kernel⟩

private theorem part4n818 : Verified (leaf row4 321350 533490 908730) 3 7 128 :=
  ⟨(.box 3 7 128),by decide +kernel⟩

private theorem part4n794 : Verified (leaf row4 321350 533490 908730) 1 3 64 :=
  branch 1 3 64 part4n795 part4n812 part4n817 part4n818

private theorem part4n819 : Verified (leaf row4 321350 533490 908730) 3 1 64 :=
  ⟨(.split (.box 5 1 128) (.box 5 3 128) (.box 7 1 128) (.box 7 3 128)),by decide +kernel⟩

private theorem part4n820 : Verified (leaf row4 321350 533490 908730) 3 3 64 :=
  ⟨(.box 3 3 64),by decide +kernel⟩

private theorem part4n564 : Verified (leaf row4 321350 533490 908730) 1 1 32 :=
  branch 1 1 32 part4n565 part4n794 part4n819 part4n820

private theorem part4n823 : Verified (leaf row4 321350 533490 908730) 1 9 128 :=
  ⟨(.split (.split (.split (.box 1 65 1024) (.box 1 67 1024) (.box 3 65 1024) (.box 3 67 1024)) (.box 1 35 512) (.box 3 33 512) (.box 3 35 512)) (.split (.box 1 37 512) (.box 1 39 512) (.box 3 37 512) (.box 3 39 512)) (.box 3 17 256) (.box 3 19 256)),by decide +kernel⟩

private theorem part4n824 : Verified (leaf row4 321350 533490 908730) 1 11 128 :=
  ⟨(.split (.box 1 21 256) (.box 1 23 256) (.box 3 21 256) (.box 3 23 256)),by decide +kernel⟩

private theorem part4n825 : Verified (leaf row4 321350 533490 908730) 3 9 128 :=
  ⟨(.box 3 9 128),by decide +kernel⟩

private theorem part4n826 : Verified (leaf row4 321350 533490 908730) 3 11 128 :=
  ⟨(.box 3 11 128),by decide +kernel⟩

private theorem part4n822 : Verified (leaf row4 321350 533490 908730) 1 5 64 :=
  branch 1 5 64 part4n823 part4n824 part4n825 part4n826

private theorem part4n827 : Verified (leaf row4 321350 533490 908730) 1 7 64 :=
  ⟨(.split (.box 1 13 128) (.box 1 15 128) (.box 3 13 128) (.box 3 15 128)),by decide +kernel⟩

private theorem part4n828 : Verified (leaf row4 321350 533490 908730) 3 5 64 :=
  ⟨(.box 3 5 64),by decide +kernel⟩

private theorem part4n829 : Verified (leaf row4 321350 533490 908730) 3 7 64 :=
  ⟨(.box 3 7 64),by decide +kernel⟩

private theorem part4n821 : Verified (leaf row4 321350 533490 908730) 1 3 32 :=
  branch 1 3 32 part4n822 part4n827 part4n828 part4n829

private theorem part4n830 : Verified (leaf row4 321350 533490 908730) 3 1 32 :=
  ⟨(.split (.box 5 1 64) (.box 5 3 64) (.box 7 1 64) (.box 7 3 64)),by decide +kernel⟩

private theorem part4n831 : Verified (leaf row4 321350 533490 908730) 3 3 32 :=
  ⟨(.box 3 3 32),by decide +kernel⟩

private theorem part4n563 : Verified (leaf row4 321350 533490 908730) 1 1 16 :=
  branch 1 1 16 part4n564 part4n821 part4n830 part4n831

private theorem part4n832 : Verified (leaf row4 321350 533490 908730) 1 3 16 :=
  ⟨(.split (.box 1 5 32) (.box 1 7 32) (.box 3 5 32) (.box 3 7 32)),by decide +kernel⟩

private theorem part4n833 : Verified (leaf row4 321350 533490 908730) 3 1 16 :=
  ⟨(.box 3 1 16),by decide +kernel⟩

private theorem part4n834 : Verified (leaf row4 321350 533490 908730) 3 3 16 :=
  ⟨(.box 3 3 16),by decide +kernel⟩

private theorem part4n562 : Verified (leaf row4 321350 533490 908730) 1 1 8 :=
  branch 1 1 8 part4n563 part4n832 part4n833 part4n834

private theorem part4n835 : Verified (leaf row4 321350 533490 908730) 1 3 8 :=
  ⟨(.box 1 3 8),by decide +kernel⟩

private theorem part4n836 : Verified (leaf row4 321350 533490 908730) 3 1 8 :=
  ⟨(.box 3 1 8),by decide +kernel⟩

private theorem part4n837 : Verified (leaf row4 321350 533490 908730) 3 3 8 :=
  ⟨(.box 3 3 8),by decide +kernel⟩

private theorem part4n561 : Verified (leaf row4 321350 533490 908730) 1 1 4 :=
  branch 1 1 4 part4n562 part4n835 part4n836 part4n837

private theorem part4n838 : Verified (leaf row4 321350 533490 908730) 1 3 4 :=
  ⟨(.box 1 3 4),by decide +kernel⟩

private theorem part4n839 : Verified (leaf row4 321350 533490 908730) 3 1 4 :=
  ⟨(.box 3 1 4),by decide +kernel⟩

private theorem part4n840 : Verified (leaf row4 321350 533490 908730) 3 3 4 :=
  ⟨(.box 3 3 4),by decide +kernel⟩

private theorem part4n560 : Verified (leaf row4 321350 533490 908730) 1 1 2 :=
  branch 1 1 2 part4n561 part4n838 part4n839 part4n840

private theorem part4n0 : Verified (leaf row4 321350 533490 908730) 0 0 1 :=
  branch 0 0 1 part4n1 part4n298 part4n535 part4n560

theorem checked4 : Verified (leaf row4 321350 533490 908730) 0 0 1 := part4n0

end Page.Twin
