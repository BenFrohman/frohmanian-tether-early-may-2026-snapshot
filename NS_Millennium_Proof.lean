/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import NS_Millennium_Proof.Modules.NS_Equations
import NS_Millennium_Proof.Modules.ArnoldGeometric
import NS_Millennium_Proof.Modules.ForMathlib.Projection
import NS_Millennium_Proof.Modules.SymplecticTether
import NS_Millennium_Proof.Modules.Uniqueness
import NS_Millennium_Proof.Modules.IndependentMajorant
import NS_Millennium_Proof.Modules.TetheredLyapunov
import NS_Millennium_Proof.Modules.GlobalRegularity

/-!
# NS_Millennium_Proof

Root entry module for the Frohmanian Symplectic Tether conditional reduction library.
-/

export SymplecticTether (TetheredBracket TetherKernel)
export GlobalRegularity (frohmanian_tether_conditional_theorem)
