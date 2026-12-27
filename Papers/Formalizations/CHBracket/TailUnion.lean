import Formalizations.CHBracket.TailStability

/-!
# The union of the protection schedules has finite rows

For every index the corresponding row is already final at that stage.
The extra distinguished row is final from the first stage.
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
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}

namespace TailSystem
variable (τ : TailSystem π)
variable {A₀ B₀ C₀ T₀ E₀ R₀ O₀ Y₂ H₃ m₀ k₀ x₁ y₁ : S.Domain}

namespace Board
variable {τ : TailSystem π} {Q h : S.Domain} (v₀ : τ.Board g₀ b Q R h)

namespace Flight
variable {v₀ : τ.Board g₀ b Q R h} (d₀' : v₀.Flight k F)
include d₀'

def Union (_d : v₀.Flight k F) (D : S.Domain) :=
  ∀ n i, Rd_entry_d n i D ↔ ∃ j p A, _d.Row j p A ∧ Rd_entry_d n i A

theorem union_fixed (u : d₀'.Union D) (s : d₀'.Row j p A) (e : Rd_entry_d n i D)
    (t : ¬ S.mem j n ∨ ¬ S.mem k n) : Rd_entry_d n i A := by
  obtain ⟨l,q,C,v,x⟩ := (u _ _).mp e
  have a := (d₀'.row_position v).2.2.1
  obtain ⟨hn,ei,_⟩ := τ.row_info a x
  by_cases lj : S.mem l j
  · exact carry (d₀'.later_rows v s lj).1.2.1.1 x
  obtain ⟨y,z⟩ := d₀'.compare_rows s v lj
  exact t.elim (fun g => y.2.1.2 _ hn g _ ei x) (fun g => z.2.1.2 _ hn g _ ei x)

theorem union :
    ∃ D, τ.Schedule g₀ D ∧ d₀'.Union D ∧ ∀ j p A, d₀'.Row j p A → S.MemberSubset A D := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  let E := g₀.E
  obtain ⟨X,x⟩ := KP.kprod_exists_l kp' w E
  obtainₛ D,d := ⟪z ∈ X | ∃ n i, kpair0_sat_l(z,n,i) ∧
    ∃ j p A, (∃ y, rd_entry0_sat_l(j,y,F) ∧ kpair0_sat_l(y,p,A)) ∧ rd_entry0_sat_l(n,i,A)⟫
  have b := cut_table kp' (R := fun n i => ∃ j p A, d₀'.Row j p A ∧ Rd_entry_d n i A) x d
  have u : d₀'.Union D := by
    intro n i
    refine (b.2 _ _).trans ⟨fun t => t.2.2,fun l => ⟨?_,?_,l⟩⟩
    · obtain ⟨_,_,_,e,t⟩ := l
      exact (τ.row_info (d₀'.row_position e).2.2.1 t).1
    obtain ⟨_,_,_,e,t⟩ := l
    exact (τ.row_info (d₀'.row_position e).2.2.1 t).2.1
  refine ⟨D,⟨?_,?_,?_⟩,u,?_⟩
  · intro z m
    obtain ⟨n,hn,i,ei,k₀⟩ := b.1 _ m
    obtain ⟨_,_,_,s,t⟩ := (u _ _).mp ⟨_,k₀,m⟩
    obtain ⟨_,_,ia,y,v⟩ := τ.row_info (d₀'.row_position s).2.2.1 t
    exact ⟨n,hn,i,ei,k₀,ia,y,v,v⟩
  · intro n _ i _ e m hm nm
    obtain ⟨j,p,A,s,t⟩ := (u _ _).mp e
    exact (u _ _).mpr ⟨j,p,A,s,τ.later (d₀'.row_position s).2.2.1 t hm nm⟩
  · intro n hn
    obtain ⟨p,A,s⟩ := d₀'.row_at hn
    obtain ⟨Y,f,t⟩ := (d₀'.row_position s).2.2.1.2.2 _ hn
    exact ⟨Y,f,fun _ ei e => t _ ei (d₀'.union_fixed u s e (.inl (KP.mem_irrefl_d kp' _)))⟩
  intro j p A s z m
  obtain ⟨n,hn,i,ei,k₀,_⟩ := (d₀'.row_position s).2.2.1.1 _ m
  exact (d _).mpr ⟨(x _).mpr ⟨n,hn,i,ei,k₀⟩,n,i,k₀,j,p,A,s,_,k₀,m⟩

end Flight
end Board
end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
