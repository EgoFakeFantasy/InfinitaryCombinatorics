import Formalizations.CHBracket.GradeFinite

/-!
# Removing one split at the first protected coordinate
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}

namespace Grades
variable (g₀ : Grades π w)

theorem peel (hw : S.IsOmega w) (h : g₀.Mask A) (fin : Finite_d (pairing π.z) w A)
    (ne : ∃ y, S.mem y A) :
    ∃ C i m n, g₀.Peel A C i m n ∧ g₀.Mask C := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  have ow := hw.isOrdinal kp'
  let E := g₀.E
  obtainₛ D,d := ⟪i ∈ E | ∃ n ∈ w, rd_entry0_sat_l(i,n,A)⟫
  have v : ∃ i, S.mem i D := by
    obtain ⟨z,hz⟩ := ne
    obtain ⟨i,ei,n,hn,p,_⟩ := h.1 _ hz
    exact ⟨i,(d _).mpr ⟨ei,n,hn,z,p,hz⟩⟩
  obtain ⟨i,hi,least⟩ := π.ord.wellOrder.least D (fun _ x => g₀.below ((d _).mp x).1) v
  obtain ⟨ei,l,hl,f⟩ := (d _).mp hi
  obtainₛ W,t := ⟪n ∈ w | rd_entry0_sat_l(i,n,A)⟫
  have fs := finite_column π.z fin (i := i) (X := W) (fun _ a => ((t _).mp a).2)
  obtain ⟨n,b,top⟩ := ZF.finite_max_l (pairing π.z) zf' hw ow fs
    (fun _ a => ((t _).mp a).1) ⟨l,(t _).mpr ⟨hl,f⟩⟩
  obtain ⟨hn,e⟩ := (t _).mp b
  obtain ⟨m,hm,sc⟩ := hw.exists_predecessor_of_mem_of_nonempty zf' hn (g₀.mask_entry h e).2.2
  obtain ⟨z,k₀,a⟩ := e
  obtain ⟨C,u⟩ := ZF.erase_set_l zf' z A
  have del : Remove_d (S := S) A C i n := by
    refine ⟨z,a,k₀,fun _ b => ((u _).mp b).1,fun b => ((u _).mp b).2 rfl,?_⟩
    exact fun y b => or_iff_not_imp_right.mpr fun q => (u _).mpr ⟨b,q⟩
  have bound : ∀ j, S.mem j w → Rd_entry_d i j C → S.mem j n := by
    rintro j hj ⟨y,g,k⟩
    apply (top j ((t _).mpr ⟨hj,y,g,del.sub _ k⟩)).resolve_right
    rintro rfl
    exact ((u _).mp k).2 (kpair_unique_l S π.z.1 g k₀)
  refine ⟨C,i,m,n,⟨ei,hm,hn,(next_index π.z.1 (ow.mem hn)).mpr sc,del,?_,bound⟩,
    fun _ x => h.1 _ (del.sub _ x),?_⟩
  · intro j ej r hr e ji
    rcases least j ((d _).mpr ⟨ej,r,hr,e⟩) with eq|ij
    · exact KP.mem_irrefl_d kp' _ ((eq _).mp ji)
    exact KP.mem_irrefl_d kp' _ ((π.ord.mem (g₀.below ei)).transitive _ ji _ ij)
  intro j ej r hr e k kr x xk
  obtain ⟨y,g,v'⟩ := id e
  apply del.retain (h.2 j ej r hr ⟨y,g,del.sub _ v'⟩ k kr x xk)
  rintro rfl rfl
  exact KP.mem_irrefl_d kp' _ ((ow.mem hr).transitive _ kr _ (bound r hr e))

theorem mask_induction (hw : S.IsOmega w)
    {P₀ : S.Domain → Prop} (h : g₀.Mask A) (fin : Finite_d (pairing π.z) w A)
    (sep : ∀ X, ∃ Y, ∀ T, S.mem T Y ↔ S.mem T X ∧ ¬ P₀ T)
    (emp : ∀ C, S.MemberSubset C A → (∀ z, ¬ S.mem z C) → P₀ C)
    (step : ∀ T C i m n, S.MemberSubset T A → g₀.Mask T → g₀.Peel T C i m n →
      g₀.Mask C → P₀ C → P₀ T) : P₀ A := by
  have zf' := ZFC.models_zf_l π.z
  let E := g₀.E
  obtainₛ U,v := ⟪𝒫(A)⟫
  obtainₛ X,x := ⟪T ∈ U | gradeMask_sat_l(w,E,T)⟫
  obtain ⟨Y,y⟩ := sep X
  by_contra no
  refine no_deletion_chain π.z hw ((y _).mpr ⟨(x _).mpr
    ⟨(v _).mpr (fun _ m => m),h⟩,no⟩) fin ?_
  intro T e small
  obtain ⟨t,l⟩ := (y _).mp e
  obtain ⟨u,a⟩ := (x _).mp t
  have sub := (v _).mp u
  have ne : ∃ z, S.mem z T := by
    by_contra none
    exact l (emp _ sub (fun _ m => none ⟨_,m⟩))
  obtain ⟨C,i,m,n,d,b⟩ := g₀.peel hw a small ne
  have r := d.2.2.2.2.1
  obtain ⟨z,k,w'⟩ := r.erase
  exact ⟨z,C,k,(y _).mpr ⟨(x _).mpr ⟨(v _).mpr (fun _ o => sub _ (r.sub _ o)),b⟩,
    fun c => l (step _ _ _ _ _ sub a d b c)⟩,w'⟩

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
