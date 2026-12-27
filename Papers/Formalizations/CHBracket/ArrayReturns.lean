import Formalizations.CHBracket.ArrayTree

/-!
# Cofinal returns to the first coordinate and to every support

The scheduler is applied to one earlier row at a time. No union of
the supports is taken outside the model.

Haoxuan Ye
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
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

set_predicate Returns_d / arrayReturns_m (w K i) in S :=
  ⟪∀ m ∈ w, ∃ t ∈ w, m ∈ t ∧ rd_entry0_sat_l(t,i,K)⟫

namespace Series
variable (v₀ : Series τ g₀ H p U D w T)
include v₀

theorem service (hw : S.IsOmega w) (fair : Fair (S := S) w D)
    (table : ∀ r i, Rd_entry_d r i K ↔ Occurs_d (S := S) T r i)
    (a : At_d (S := S) T n J F) (hx : Word_d (S := S) w x) (hk : S.mem k w)
    (hm : S.mem m w) :
    ∃ t i, S.mem t w ∧ S.mem m t ∧ Rd_entry_d t i K ∧ Duty τ g₀ U n J F x k i := by
  obtain ⟨t,ht,nt,mt,b⟩ := fair.late (v₀.index a) hx hk hm
  obtain ⟨l,sc,hl⟩ := hw.1.2 _ ht
  obtain ⟨O,G,g⟩ := v₀.get hl
  obtain ⟨i,_,e⟩ := (v₀.layer g).1.1.2.1 _ sc.predecessor_mem
  exact ⟨t,i,ht,mt,(table _ _).mpr ⟨_,_,_,g,e⟩,
    (v₀.between a g (succ_sub sc _ nt)).2 _ sc.predecessor_mem nt _ e _ _ b⟩

theorem root_returns (hw : S.IsOmega w) (fair : Fair (S := S) w D)
    (table : ∀ r i, Rd_entry_d r i K ↔ Occurs_d (S := S) T r i) :
    Returns_d (S := S) w K τ.α := by
  obtain ⟨n,o,hn⟩ := hw.1.1
  obtain ⟨l,sc,hl⟩ := hw.1.2 _ hn
  obtain ⟨J,F,a⟩ := v₀.get hn
  intro m hm
  obtain ⟨t,i,ht,mt,e,d⟩ := v₀.service hw fair table a
    (x := l) ⟨l,hl,fun _ h => h⟩ hn hm
  have b : ¬ S.MemberSubset l n := fun h => o n (h _ sc.predecessor_mem)
  exact ⟨_,ht,mt,(d.2 b).1 (o _) ▸ e⟩

theorem repeats (hw : S.IsOmega w) (fair : Fair (S := S) w D)
    (table : ∀ r i, Rd_entry_d r i K ↔ Occurs_d (S := S) T r i)
    (e : Rd_entry_d r i K) : Returns_d (S := S) w K i := by
  obtain ⟨n,J,F,a,g⟩ := (table _ _).mp e
  have hn := v₀.index a
  have ow := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))
  have hr := ow.transitive _ hn _ (coords π.z (v₀.layer a).1.1 g).1
  obtain ⟨l,sc,hl⟩ := hw.1.2 _ hn
  intro m hm
  obtain ⟨t,j,ht,mt,f,d⟩ := v₀.service hw fair table a
    (x := l) ⟨l,hl,fun _ h => h⟩ hr hm
  have b : ¬ S.MemberSubset l n := fun h => no_bit π.z h sc.predecessor_mem
  obtain rfl := (d.2 b).2 _ g
  exact ⟨_,ht,mt,f⟩

theorem changes (hw : S.IsOmega w) (fair : Fair (S := S) w D) (book : π.Book w U)
    (table : ∀ r i, Rd_entry_d r i K ↔ Occurs_d (S := S) T r i)
    (a : At_d (S := S) T n J F) (e : Rd_entry_d x q F)
    (ei : g₀.Active i) (ia : ¬ S.mem i τ.α) (c : π.Change q i) :
    Returns_d (S := S) w K i := by
  obtain ⟨X,b,h⟩ := (v₀.layer a).2.2
  obtain ⟨f,u⟩ := book.total _ (has h e)
  obtain ⟨k,hk,l⟩ := (book.lists _ _ u).2 _ (g₀.below ei) c
  intro m hm
  obtain ⟨t,j,ht,mt,g,d⟩ := v₀.service hw fair table a
    ⟨_,v₀.index a,(b _).mp (site h e)⟩ hk hm
  obtain rfl := d.1 i ⟨ei,ia,q,f,e,u,l⟩
  exact ⟨_,ht,mt,g⟩

end Series
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
