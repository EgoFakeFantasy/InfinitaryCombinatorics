import Formalizations.UniversalNull.PrefixClopen

/-! The canonical pattern refinements cover an old clopen. Compute the
upper bound in the actual two-step algebra via the finite cover law. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}


open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
variable {A₁ S₁ A₂ S₂ z₂ H₁ H₂ D₂ V₂ q₁ W₁ W₂ W₃ G₁ R₁ ψ : M.Domain}

theoremₛ link_join (hw : M.IsOmega w) (power : pow P w)
    (random : Full_d pairs w P D₂ V₂) (reg : Regular_d M D₂ V₂ A₂ S₂ z₂)
    (map : ClopenMap_d pairs w P A z A₁ S₁ H₁ L) (lk : ClopenLink_d pairs w P D₂ L H₂)
    (fin : Finite_d pairs w C) (grid : Bits_d M w C J o e)
    (hN : M.mem N w) (lay : Layout_d M P n N C) (ha : M.mem a w)
    (fn : M.IsSetFunctionFromTo pairs I C P) (box : BoxVal_d pairs w P D₂ C J o e a I W₂)
    (vu : ent W₂ W₃ H₂) (hm : M.mem m w) (am : M.MemberSubset a m) (hb : M.mem b A₁)
    (upper : ∀ E, Pattern_d pairs P C I a m E → ∀ x y, BoxVal_d pairs w P D₂ C J o e m E x →
      ent x y H₂ → ent y b S₁) : ent W₃ b S₁ := by
  obtain_dep ⟨X,ev,xu⟩ := box
  have cl := event_clopen Z hw fin grid hN lay ha ev
  have image := (read_link Z hw power random map lk cl xu).mp vu
  obtain_dep ⟨B,fl,pat⟩ := patterns Z hw hm fin P I a
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ f,ff,graph := ⟪E ∈ B ↦ Y ∈ Q | event_sat_l(P,C,J,o,e,m,E,Y)⟫ using pairs
  case total => exact fun E _ => event Z P C J o e m E
  case unique => exact fun _ _ _ _ => same_event Z
  case bound => exact fun _ Y _ ev => (pq Y).mpr (fun x h => ((ev x).mp h).1)
  obtainₛ K,ran := ⟪ranₛ(f)⟫
  have fk : M.IsSetFunctionFromTo pairs f B K := by
    refine ⟨ff.1,ff.2.1,?_⟩
    intro E he
    obtain_dep ⟨Y,_,ey⟩ := ff.2.2 E he
    exact ⟨Y,(ran Y).mpr ⟨E,ey⟩,ey⟩
  have small := ZF.finite_image_l pairs zf hw fl fk (by
    intro Y hy
    obtain_dep ⟨E,ey⟩ := (ran Y).mp hy
    exact ⟨E,ff.input_mem_of_pairMember ey,ey⟩)
  apply (map.2 X W₃ image).2.2.2.2 K small _ _ b hb
  · intro Y hy v yv
    obtain_dep ⟨E,ey⟩ := (ran Y).mp hy
    obtain ⟨he,ev'⟩ := (graph E Y).mp ey
    have p := (pat E).mp he
    obtain_dep ⟨x,_,_,Y',ev'',rep⟩ := event_value Z hw power random reg fin grid hN lay hm p.1.1
    have eq := same_event Z ev' ev''
    subst Y'
    exact upper E p x v ⟨Y,ev',rep⟩ ((lk x v).mpr ⟨Y,yv,rep⟩)
  · intro Y hy
    obtain_dep ⟨E,ey⟩ := (ran Y).mp hy
    exact event_clopen Z hw fin grid hN lay hm ((graph E Y).mp ey).2
  intro x hx
  obtain ⟨xp,rd⟩ := (ev x).mp hx
  obtain_dep ⟨E,hE,read⟩ := refine_point Z hw power grid lay hm am fn rd
  obtain_dep ⟨Y,yk,ey⟩ := fk.2.2 E ((pat E).mpr hE)
  exact ⟨Y,yk,(((graph E Y).mp ey).2 x).mpr ⟨xp,read⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
