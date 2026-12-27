import Formalizations.CHBracket.TailUnion

/-!
# Graded fusion of states in the quotient

The resulting state represents a lower bound of the projected sequence.
Its schedule can include further coordinates after the distinguished row.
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
include v₀

theorem graded (fusion : τ.Fusion g₀) : Pool.Graded (pairing π.z) w Q R := by
  refine ⟨fun _ hn _ m => v₀.refl hn m,fun _ _ _ _ _ _ _ _ => v₀.trans,
    fun _ _ a _ _ _ _ _ => v₀.lower a,?_⟩
  intro k hk F fn step x first
  have d : v₀.Flight k F := ⟨hk,fn,step⟩
  obtain ⟨o,e,ho⟩ := v₀.hw.1.1
  have v := first _ e ho
  have hx := fn.output_mem_of_pairMember v
  obtain ⟨p,A,c,hp,s,a,_⟩ := v₀.unpack hx
  have u : d.Row o p A := ⟨x,v,c⟩
  obtain ⟨r,hr,rp,g,l⟩ := d.bound fusion u
  obtain ⟨D,t,z,w'⟩ := d.union
  obtain ⟨U,book⟩ := π.book v₀.counted
  obtain ⟨C,m,h',b'⟩ := τ.delay v₀.hw book t hk (τ.has hr)
  obtain ⟨y,hy,k₀⟩ := v₀.pair (p := r) (A := C)
    ⟨hr,τ.trans v₀.base s (τ.actual hr rp),m,h'⟩
  have sub (j q B) (f : d.Row j q B) : S.MemberSubset B C :=
    fun _ h => b'.1 _ (w' _ _ _ f _ h)
  refine ⟨y,hy,(v₀.triple hk hx hy c k₀).mpr
    (τ.refine_weak hr rp ⟨sub _ _ _ u,?_⟩ g),?_⟩
  · intro j hj kj i ei h
    exact d.union_fixed z u (b'.2 _ hj kj _ ei h) (.inr kj)
  intro j a' f
  have ma := fn.output_mem_of_pairMember f
  obtain ⟨q,B,t',_,_,s',_⟩ := v₀.unpack ma
  have i : d.Row j q B := ⟨a',f,t'⟩
  have none {H n i} (a : τ.Schedule g₀ H) (v : Rd_entry_d n i H) (on' : ¬ S.mem o n) :
      False := by
    have p' := τ.row_info a v
    obtain ⟨x',t₁⟩ := p'.2.2.2
    rcases (v₀.hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))).compare_eq_l π.z.1 ho p'.1
      with rfl|h|h
    · exact e _ t₁
    · exact on' h
    exact e _ h
  exact ⟨o,ho,(v₀.triple ho ma hy t' k₀).mpr
    ⟨l _ _ _ i,⟨sub _ _ _ i,fun _ _ n _ _ v => (none m v n).elim⟩,
      fun _ _ v => (none s' v (e _)).elim⟩⟩

theorem extend (m : S.mem x Q) (hn : S.mem n w) :
    ∃ p D, Rd_entry_d x p h ∧ g₀.Budget D ∧ g₀.BackOf τ.α D ∧
      ∀ q, S.mem q τ.Q → g₀.Save D p q →
        ∃ y, S.mem y Q ∧ Pool.Triple_d (S := S) R n y x ∧ Rd_entry_d y q h := by
  obtain ⟨p,A,e,_,pb,s,_⟩ := v₀.unpack m
  obtain ⟨U,book⟩ := π.book v₀.counted
  obtain ⟨D,u,d,t⟩ := τ.refine_budget v₀.hw book s hn p
  refine ⟨p,D,v₀.entry e m,u,d,?_⟩
  intro q hq l
  obtain ⟨C,a,v,f⟩ := t q hq l
  obtain ⟨y,b',k₀⟩ := v₀.pair (p := q) (A := C) ⟨hq,τ.trans v₀.base pb f.1,a,v⟩
  exact ⟨y,b',(v₀.triple hn m b' e k₀).mpr f,v₀.entry k₀ b'⟩

end Board
end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
