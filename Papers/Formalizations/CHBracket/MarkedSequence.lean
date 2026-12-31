import Formalizations.CHBracket.MarkedLimit
import Formalizations.CHBracket.MarkedBoolean

/-!
# A coherent sequence of decision tables in the ground

Extend a maximal history at its first missing cut. The domain,
history, first missing index and new table are all internal.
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

namespace Marking
variable {P Q : System S J} (m : Marking P Q)
variable {U V W A X F G H d e r E : S.Domain}

theorem insert_history (t : m.History E) (k : S.mem i J)
    (gap : ¬ ∃ A, Rd_entry_d i A E)
    (earlier : ∀ j, S.mem j J → S.mem j i → ∃ A, Rd_entry_d j A E)
    (f : m.MaximalAt i F)
    (l : ∀ j, S.mem j J → S.mem j i → ∀ A, Rd_entry_d j A E → Includes_d (S := S) P.B A F)
    (b : ∀ j A, Rd_entry_d j A G ↔ Rd_entry_d j A E ∨ j = i ∧ A = F) : m.History G := by
  intro j h U u
  rcases (b _ _).mp u with a|⟨rfl,rfl⟩
  · have ne : j ≠ i := fun e => gap ⟨U,e ▸ a⟩
    obtain ⟨w,x,y⟩ := t j h U a
    refine ⟨w,fun _ r => x _ (((b _ _).mp r).resolve_right fun q => ne q.1),?_⟩
    intro n v g
    obtain ⟨D,p,q⟩ := y _ v g
    exact ⟨D,(b _ _).mpr (.inl p),q⟩
  refine ⟨f,?_,?_⟩
  · intro A r
    exact (((b _ _).mp r).resolve_left (fun p => gap ⟨_,p⟩)).2.symm
  intro n v g
  obtain ⟨D,p⟩ := earlier _ v g
  exact ⟨D,(b _ _).mpr (.inl p),l n v g _ p⟩

theorem history (o : ∀ i, S.mem i J → S.IsOrdinal i) :
    ∃ E, m.History E ∧ ∀ i, S.mem i J → ∃ F, Rd_entry_d i F E := by
  have Z := P.zf
  obtain ⟨X,x⟩ := rectangle P Q
  obtain ⟨D,t⟩ := ZF.exists_powerSet Z X
  obtain ⟨Y,y⟩ := KP.kprod_exists_l P.kp J D
  obtain ⟨E,s,u,z⟩ := m.maximal_history Y
  refine ⟨E,u,fun j h => ?_⟩
  by_contra no
  obtainₛ A, a := ⟪i ∈ J | ¬ ∃ F, rd_entry0_sat_l(i,F,E)⟫
  obtain ⟨i,p,r⟩ := KP.mem_minimal_exists_d P.kp ⟨j,(a j).mpr ⟨h,no⟩⟩
  obtain ⟨k,gap⟩ := (a i).mp p
  have earlier : ∀ l, S.mem l J → S.mem l i → ∃ F, Rd_entry_d l F E := by
    intro l n g
    exact Classical.byContradiction (fun b => r _ ((a _).mpr ⟨n,b⟩) g)
  obtain ⟨F,b,f,l⟩ := m.next_table u k (o i k) x
  obtain ⟨c,d⟩ := (kp_pair_l P.kp).total i F
  obtain ⟨G,q⟩ := KP.exists_insert P.kp E c
  have sub : S.MemberSubset G Y := fun _ n =>
    ((q _).mp n).elim (fun t' => s _ t') (fun eq =>
      eq.symm ▸ (y c).mpr ⟨i,k,F,(t _).mpr b,d⟩)
  have ext : S.MemberSubset E G := fun _ m' => (q _).mpr (.inl m')
  have v : m.History G := by
    apply m.insert_history u k gap earlier f l
    intro n H
    constructor
    · rintro ⟨w,e,m'⟩
      rcases (q _).mp m' with a'|rfl
      · exact .inl ⟨_,e,a'⟩
      exact .inr ((kp_pair_l P.kp).injective e d)
    rintro (r'|⟨rfl,rfl⟩)
    · exact subset ext r'
    exact ⟨c,d,(q _).mpr (.inr rfl)⟩
  exact gap ⟨F,c,d,z _ sub v ext c ((q _).mpr (.inr rfl))⟩

theorem coherent (o : ∀ i, S.mem i J → S.IsOrdinal i) :
    ∃ E, m.History E ∧ (∀ i, S.mem i J → ∃ F, Rd_entry_d i F E ∧ m.MaximalAt i F) ∧
      ∀ i, S.mem i J → ∀ j, S.mem j J → S.mem i j → ∀ F G, Rd_entry_d i F E →
        Rd_entry_d j G E → ∀ d, P.Has d → ∀ U, Q.Open U → Q.Early i U →
          (Rd_entry_d d U F ↔ Rd_entry_d d U G) := by
  obtain ⟨E,t,g⟩ := m.history o
  refine ⟨E,t,?_,?_⟩
  · intro i k
    obtain ⟨F,h⟩ := g _ k
    exact ⟨F,h,m.full t k h⟩
  intro i k j l ij F G a b d h U u e
  exact m.agree k (m.full t k a) (m.full t l b).1 (m.earlier t k l ij a b) h u e

end Marking
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
