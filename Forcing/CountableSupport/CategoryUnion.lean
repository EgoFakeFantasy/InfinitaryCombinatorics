import CategoryMinima

/-! The full ideal is closed under internally countable unions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

/-- Interleave all the dense rows, including for a family without a
chosen enumeration. Slots outside the injection have the full open set. -/
theoremₛ merge_codes (hw : M.IsOmega w) (S : M.Domain)
    (size : M.CardinalLessOrEqual pairs H w) (dense : ∀ D, M.mem D H → DenseRows_d M w S D) :
    ∃ R, DenseRows_d M w S R ∧ ∀ x, Meets_d M w S R x →
      ∀ D, M.mem D H → Meets_d M w S D x := by
  obtainₛ P,prod := ⟪H × w⟫ using pairs
  obtainₛ W,square := ⟪w × S⟫ using pairs
  obtain_dep ⟨J,inj⟩ := ZF.countable_product_l pairs zf hw size
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h)) prod
  obtainₛ R,mem := ⟪v ∈ W | ∃ k t, kpair_sat_l(v,k,t) ∧
    ∀ u D i, entry_sat_l(u,k,J) → kpair_sat_l(u,D,i) → entry_sat_l(i,t,D)⟫
  refine ⟨R,?_,?_⟩
  · intro k hk s hs
    have row t (ht : M.mem t S) (st : M.MemberSubset s t)
        (law : ∀ u D i, Entry_d M u k J → KPair_d M u D i → Entry_d M i t D) :
        ∃ r, M.mem r S ∧ M.MemberSubset s r ∧ Entry_d M k r R := by
      obtain_dep ⟨v,vt⟩ := (pairs).total k t
      exact ⟨t,ht,st,v,vt,(mem v).mpr ⟨(square v).mpr ⟨k,hk,t,ht,vt⟩,k,t,vt,law⟩⟩
    by_cases used : ∃ u, Entry_d M u k J
    · obtain_dep ⟨u,uk⟩ := used
      obtain_dep ⟨D,hd,i,hi,di⟩ := (prod u).mp (inj.1.input_mem_of_pairMember uk)
      obtain_dep ⟨t,ht,st,it⟩ := dense D hd i hi s hs
      apply row t ht st
      intro v E j vk ej
      have eq := inj.2 u v k uk vk
      subst v
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M di ej
      exact it
    exact row s hs (fun _ h => h) (fun u _ _ uk _ => (used ⟨u,uk⟩).elim)
  intro x all D hd i hi
  obtain_dep ⟨u,di⟩ := (pairs).total D i
  obtain_dep ⟨k,hk,uk⟩ := inj.1.2.2 u ((prod u).mpr ⟨D,hd,i,hi,di⟩)
  obtain_dep ⟨t,ht,⟨v,vt,hv⟩,tx⟩ := all k hk
  obtain_dep ⟨_,l,s,vs,law⟩ := (mem v).mp hv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M vt vs
  exact ⟨t,ht,law u D i uk di,tx⟩

theoremₛ countable_union (hw : M.IsOmega w) (size : M.CardinalLessOrEqual pairs A w)
    (all : ∀ X, M.mem X A → Meager_d M w S X)
    (cover : ∀ x, M.mem x Y → ∃ X, M.mem X A ∧ M.mem x X) : Meager_d M w S Y := by
  obtainₛ W,prod := ⟪w × S⟫ using pairs
  obtain_dep ⟨H,count,dense,chosen⟩ := code_family Z prod (hw.isOrdinal kp) size all
  obtain_dep ⟨R,hr,law⟩ := merge_codes Z hw S count (fun D hd => (dense D hd).2)
  refine ⟨R,hr,fun x hx meet => ?_⟩
  obtain_dep ⟨X,hX,inX⟩ := cover x hx
  obtain_dep ⟨D,hd,_,miss⟩ := chosen X hX
  exact miss x inX (law x meet D hd)

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
