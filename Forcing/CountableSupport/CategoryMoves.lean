import CategoryIdentities

/-! Encode simultaneous entry into the first k dense rows by one move from state k. -/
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

section
variable (M : Structure.{u})

/-- The current state k names a finite word. Moving to j extends that
word while settling at least the digit in position k. -/
set_predicate Move_d / move_m (J k j) in M :=
  ⟪k ∈ j ∧ ∀ s r, entry_sat_l(k,s,J) → entry_sat_l(j,r,J) →
    s ⊆ r ∧ ∃ a, entry_sat_l(k,a,r)⟫

set_predicate Visit_d / visit_m (S R J k j) in M :=
  ⟪Move_d(J,k,j) ∧ ∀ r, entry_sat_l(j,r,J) →
    ∀ i ∈ k, ∃ t ∈ S, entry_sat_l(i,t,R) ∧ t ⊆ r⟫

set_predicate Guide_d / guide_m (S J R f) in M :=
  ⟪∀ k j, entry_sat_l(k,j,f) → Visit_d(S,R,J,k,j)⟫
end

theoremₛ decide_digit (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (hs : M.mem s S) (hk : M.mem k w) :
    ∃ r, M.mem r S ∧ M.MemberSubset s r ∧ ∃ a, Entry_d M k a r := by
  obtain_dep ⟨n,hn,fs⟩ := (space s).mp hs
  obtain_dep ⟨m,hm,nm,km⟩ := Localization.common_length Z hw hn hk
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨r,fr,sr,_⟩ := pad Z fs nm ho
  exact ⟨r,(space r).mpr ⟨m,hm,fr⟩,sr,(fr.2.1 k).mp km⟩

theoremₛ visit (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (plan : Schedule pairs w S J) (ready : Ready_d M w S R p) (hp : M.mem p N)
    (hk : M.mem k w) : ∃ j, M.mem j w ∧ Visit_d M S R J k j := by
  obtain_dep ⟨s,hs,ks⟩ := plan.1.2.2 k hk
  obtain_dep ⟨b,hb,pay⟩ := cost Z hw space.1 plan ready hk
  obtain_dep ⟨t,ht,follow⟩ := follow_word Z hw space.1 ((space.2 p).mp hp) hs hb
  obtain_dep ⟨r,hr,tr,digit⟩ := decide_digit Z hw space.1 ht hk
  obtain_dep ⟨j,hj,kj,jr⟩ := plan.2 r hr k hk
  refine ⟨j,hj,⟨kj,?_⟩,?_⟩
  · intro a u ka ju
    have eq := plan.1.1.2 k s a ks ka
    have eq' := plan.1.1.2 j r u jr ju
    subst a u
    exact ⟨fun v hv => tr v (follow.1 v hv),digit⟩
  intro u ju i hi
  have eq := plan.1.1.2 j r u jr ju
  subst u
  obtain_dep ⟨l,hl,a,ha,fa,ia,sa,agree⟩ := pay s ks i hi
  have sub := follows_entrance Z fa sa agree (((hw.isOrdinal kp).mem hb).transitive.memberSubset hl) follow
  exact ⟨a,ha,ia,fun v hv => tr v (sub v hv)⟩

theoremₛ guide (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (plan : Schedule pairs w S J) (dense : DenseRows_d M w S R) :
    ∃ f, M.mem f N ∧ Guide_d M S J R f := by
  obtain_dep ⟨B,hb,ready⟩ := ready_except Z hw space dense
  obtain_dep ⟨Q,rows,miss⟩ := hb.2
  obtain_dep ⟨p,fp,all⟩ := comeager Z hw space.1 rows
  have hp := (space.2 p).mpr fp
  have ok := ready p hp (fun bad => miss p bad all)
  let ρ := (((Definable.nilEnv w).push S).push R).push J
  let φ : BinarySchema 3 := {
    code := closedₛ visit_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel k j : φ.denote ρ k j ↔ Visit_d M S R J k j :=
    readₛ visit_sat_l M Z.1 ((ρ.push k).push j)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,ff,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro k hk
    obtain_dep ⟨j,hj,next⟩ := visit Z hw space plan ok hp hk
    exact ⟨j,hj,(rel k j).mpr next⟩)
  exact ⟨f,(space.2 f).mpr ff,fun k j kj => (rel k j).mp (law k j kj)⟩

theoremₛ fallback (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (plan : Schedule pairs w S J) :
    ∃ f, M.IsSetFunctionFromTo pairs f w w ∧ ∀ k j, Entry_d M k j f → Move_d M J k j := by
  obtainₛ R,prod := ⟪w × S⟫ using pairs
  have dense : DenseRows_d M w S R := by
    intro i hi s hs
    obtain_dep ⟨v,vs⟩ := (pairs).total i s
    exact ⟨s,hs,fun _ h => h,v,vs,(prod v).mpr ⟨i,hi,s,hs,vs⟩⟩
  obtain_dep ⟨f,hf,moves⟩ := guide Z hw space plan dense
  exact ⟨f,(space.2 f).mp hf,fun k j kj => (moves k j kj).1⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
