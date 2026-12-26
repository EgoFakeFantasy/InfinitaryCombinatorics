import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Base

/-! # Eliminating all ordinary grades at a terminal step

A first covering grade is either zero or produces the adjacent pair
for the registered club. Neither alternative survives at a bad cut.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {U₀ X₀ P g : M.Domain}
variable {L n m J R' Q A' H₀ : M.Domain}

variable {ν : M.Domain}

theoremₛ FirstReaching.no_grades (first : FirstReaching k w μ r P β z d a Y)
    (site : WindowSite k w χ μ β s P X) (succ : M.SuccessorOf s χ)
    (sr : M.mem s r) (rm : M.mem r μ) (inf : M.IsInfiniteCardinal I w χ)
    (next : M.IsHartogsNumber I μ χ) (lc : Ja_value_d P c X)
    (mx : M.mem μ X) (cut : Ra_cut_d P X A) (it : Dj_iterable_d k μ X A)
    (sc : M.SuccessorOf a c) (step : Ja_step_d P X Y)
    (sb : M.MemberSubset s β) (cf : M.IsCofinality I ν β) (wn : M.mem w ν)
    (board : TraceBoard I χ μ P s A' Q) (no : NoTrace k χ Q β) :
    ¬ GradedCover k w X A s β := by
  intro cover
  haveₛ⟨X₀,U₀,V,_,ux,iter⟩ := first.2.2.1.2.2
  have lev : Ra_level_d P X :=
    ⟨c,(first.2.2.1.1.level_l Z).1.mem sc.predecessor_mem,lc⟩
  rcases site.first_grade C lev mx cut succ sb cf wn ux iter step first.2.1 cover with
      ⟨L,G,ord,flag,fill⟩ | gap
  · exact first.no_flag C site succ sr rm inf next sc.predecessor_mem lc cut it ord flag fill
  haveₛ⟨D,club,traces⟩ := grade_clubs C w χ μ β s P X A site.omega site.wc site.cb site.bm
    site.regular site.filter site.ordinal site.cs sb site.cut site.charts lev mx cut
    ⟨d,X₀,U₀,Y,V,first.2.1,ux,iter,step⟩ gap A' Q board
  exact no D club (traces.late site.cut.1.1)

end InfinitaryCombinatorics.DoddJensen.Guessing
