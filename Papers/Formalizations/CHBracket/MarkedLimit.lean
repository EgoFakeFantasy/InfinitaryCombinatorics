import Formalizations.CHBracket.MarkedHistory

/-!
# Combining all earlier cuts, including at limits

For two requirements take the later of their indices. Top is allowed
even if there is no earlier index. This argument uses binary meets
and makes no assertion of countable preservation.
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

theorem prior (t : m.History E) (v : S.mem i J) :
    ∃ G, ∀ d, P.Has d → ∀ U, Rd_entry_d d U G ↔ Prior_d (S := S) J Q.B E i d U := by
  have Z := P.zf
  let C := Q.B
  obtain ⟨X,x⟩ := rectangle P Q
  obtainₛ G, g := ⟪z ∈ X | ∃ d U, kpair_sat_l(z,d,U) ∧ prior_sat_l(J,C,E,i,d,U)⟫
  refine ⟨G,fun d h U => ⟨?_,?_⟩⟩
  · rintro ⟨z,p,k⟩
    obtain ⟨_,_,_,l,a⟩ := (g _).mp k
    obtain ⟨rfl,rfl⟩ := (kp_pair_l P.kp).injective p l
    exact a
  intro a
  obtain ⟨z,p⟩ := (kp_pair_l P.kp).total d U
  refine ⟨z,p,(g _).mpr ⟨(x _).mpr ⟨_,h,U,?_,p⟩,d,U,p,a⟩⟩
  rcases a with rfl|⟨j,k,l,F,q,r⟩
  · exact Q.top
  exact m.valid (m.persists t v k l q) h r

theorem prior_meet (t : m.History E) (o : S.IsOrdinal i) (h : P.Has d)
    (u : Prior_d (S := S) J Q.B E i d U) (v : Prior_d (S := S) J Q.B E i d V)
    (g : Inter_d (S := S) U V W) : Prior_d (S := S) J Q.B E i d W := by
  rcases u with rfl|⟨j,k,l,F,p,a⟩
  · rcases v with rfl|⟨j,k,l,F,p,b⟩
    · exact .inl (P.z.1.eq_of_same_members _ _ fun x => (g x).trans and_self_iff)
    have f := (m.full t k p).1
    exact .inr ⟨j,k,l,F,p,f.2.2 _ h _ _ _ (m.all f h) b g⟩
  have f := (m.full t k p).1
  rcases v with rfl|⟨j',k',l',G,q,b⟩
  · exact .inr ⟨j,k,l,F,p,f.2.2 _ h _ _ _ a (m.all f h) g⟩
  have r := (m.full t k' q).1
  rcases KP.ordinal_trichotomy_l P.kp (o.mem l) (o.mem l') with e|e|e
  · subst j'
    have eq := (t j k F p).2.1 G q
    subst G
    exact .inr ⟨j,k,l,F,p,f.2.2 _ h _ _ _ a b g⟩
  · exact .inr ⟨j',k',l',G,q,r.2.2 _ h _ _ _ (m.earlier t k k' e p q _ h _ a) b g⟩
  exact .inr ⟨j,k,l,F,p,f.2.2 _ h _ _ _ a (m.earlier t k' k e q p _ h _ b) g⟩

theorem combine (t : m.History E) (v : S.mem i J) (o : S.IsOrdinal i) :
    ∃ G, m.Accepts i G ∧ ∀ j, S.mem j J → S.mem j i → ∀ F, Rd_entry_d j F E →
      Includes_d (S := S) P.B F G := by
  obtain ⟨G,s⟩ := m.prior t v
  refine ⟨G,⟨fun _ h => (s _ h _).mpr (.inl rfl),?_,?_⟩,
    fun j k l F p _ h _ a => (s _ h _).mpr (.inr ⟨j,k,l,F,p,a⟩)⟩
  · intro d h U u
    rcases (s _ h _).mp u with rfl|⟨j,k,l,F,p,a⟩
    · exact ⟨Q.top,Q.top_early,fun _ b _ => (s _ b _).mpr (.inl rfl),
        fun _ b _ => (s _ b _).mpr (.inl rfl),fun x b _ => ⟨x,b,Q.refl b⟩⟩
    obtain ⟨b,c,r,y,z⟩ := (m.persists t v k l p).2.1 _ h _ a
    exact ⟨b,c,fun _ n e => (s _ n _).mpr (.inr ⟨j,k,l,F,p,r _ n e⟩),
      fun _ n e => (s _ n _).mpr (.inr ⟨j,k,l,F,p,y _ n e⟩),z⟩
  intro d h U V W a b g
  exact (s _ h _).mpr (m.prior_meet t o h ((s _ h _).mp a) ((s _ h _).mp b) g)

theorem next_table (t : m.History E) (v : S.mem i J) (o : S.IsOrdinal i)
    (z : Rectangle P Q X) :
    ∃ G, S.MemberSubset G X ∧ m.MaximalAt i G ∧ ∀ j, S.mem j J → S.mem j i →
      ∀ F, Rd_entry_d j F E → Includes_d (S := S) P.B F G := by
  obtain ⟨A,h,r⟩ := m.combine t v o
  obtain ⟨B,b,s⟩ := m.maximize h
  obtain ⟨G,g,a,l⟩ := m.trim z b.1
  refine ⟨G,g,⟨a,fun V u e _ k W p => (l _ k _).mp (b.2 _ u
    (fun _ n _ q => e _ n _ ((l _ n _).mp q)) _ k W p)⟩,?_⟩
  exact fun j k n _ y _ d _ w => (l _ d _).mp (s _ d _ (r j k n _ y _ d _ w))

end Marking
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
