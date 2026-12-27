import Formalizations.CHBracket.HeightForced

/-!
# Height increases and a local upper bound on a name

A canonical split raises both height bounds. Below any prefix
one can also find a finite bound which no further prefix forces
for the original tree.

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

variable {κ X Y A B R C Q : S.Domain}
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open CountableModels.SetForcing
namespace Transition
variable (J₀ : Transition S γ B R D V)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l J₀.z))
local notation "baseZF" => ZFC.models_zf_l J₀.z
variable {U₀ : S.Domain → Prop}
local notation "Ext" => J₀.extension U₀
open Protected
variable {a' b' c' d' e' f' g' s' t' p' q' r' x' y' z' : S.Domain}
local notation "ez" => preserves_zfc_l J₀.start.order J₀.z

theorem rank_pair (sacks : J₀.SacksFiber) (hw : S.IsOmega w) (hn : S.mem n w)
    (sc : S.SuccessorOf m n) (e : J₀.Duo p q r) (d : J₀.Rank n p) :
    J₀.Rank m q ∧ J₀.Rank m r := by
  obtain ⟨x,s,t,u,f,g,h⟩ := J₀.duo_read e
  have both : ∀ U, ∀ gen : Generic_d S B R B U, U x →
      ∀ a b : (J₀.extension U).Domain, Qval_d S B R B U t a → Qval_d S B R B U u b →
        Protected.Tall_d (pairing (ez gen)) (J₀.lift gen m) a ∧
        Protected.Tall_d (pairing (ez gen)) (J₀.lift gen m) b := by
    intro U gen gx a b va vb
    obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U
    obtain ⟨W,X,L,omega,o⟩ := sacks _ gen _ _ vQ vT
    obtain ⟨z,vz⟩ := name_value_l (R := R) (z := B) (U := U) f.name
    have hp := ((o.cond _).mp (f.member gen gx vQ vz)).1
    have pair := (canonical_at (ez gen) omega hp).mp
      ((J₀.duo_iff f g h).mp e U gen gx _ _ _ vz va vb)
    have high := (tall_at (ez gen) omega hp).mp ((J₀.rank_iff f).mp d U gen gx _ vz)
    have le : (J₀.extension U).mem (J₀.lift gen n) W := by
      rw [Structure.IsOmega.eq_l (ez gen).1 omega (J₀.lift_omega hw gen)]
      exact (J₀.full gen _ _).mpr ⟨n,hn,rfl⟩
    have v := tall_pair (ez gen) omega hp le (J₀.successor gen sc) pair high
    exact ⟨⟨W,X,omega,hp.1,v.1⟩,W,X,omega,hp.1,v.2⟩
  refine ⟨(J₀.rank_iff g).mpr ?_,(J₀.rank_iff h).mpr ?_⟩
  · intro U gen gx a va
    obtain ⟨b,vb⟩ := name_value_l (R := R) (z := B) (U := U) h.name
    exact (both _ gen gx _ _ va vb).1
  intro U gen gx b vb
  obtain ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := U) g.name
  exact (both _ gen gx _ _ va vb).2

theorem bound (sacks : J₀.SacksFiber) (hw : S.IsOmega w) (f : J₀.Cell x s p)
    (ha : S.mem a B) (ax : Entry_d S a x R) :
    ∃ n, S.mem n w ∧ ∃ b, S.mem b B ∧ Entry_d S b a R ∧
      ∀ d, S.mem d B → Entry_d S d b R → ¬ J₀.TallAt n d s := by
  have zf' := ZFC.models_zf_l J₀.z
  obtain ⟨U,gen,ga⟩ := J₀.through ha
  have gx := gen.upward _ _ ga f.pre ax
  obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U
  obtain ⟨W,X,L,omega,o⟩ := sacks _ gen _ _ vQ vT
  obtain ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := U) f.name
  obtain ⟨j,hj,low⟩ := Protected.short (ez gen) omega ((o.cond _).mp (f.member gen gx vQ vy)).1
  rw [Structure.IsOmega.eq_l (ez gen).1 omega (J₀.lift_omega hw gen)] at hj
  obtain ⟨n,hn,rfl⟩ := (J₀.full gen _ _).mp hj
  refine ⟨n,hn,?_⟩
  by_contra bad
  let t := J₀.b
  obtainₛ Y,k' := ⟪d ∈ B | heightTallAt_sat_l(B,R,t,n,d,s)⟫
  obtain ⟨r,gr,h⟩ := gen.meets a ga Y (by
    intro b hb
    by_contra no
    apply bad
    refine ⟨b,hb.1,hb.2.2,?_⟩
    intro d hd e v
    exact no ⟨d,⟨hd,J₀.nonzero hd,e⟩,(k' _).mpr ⟨hd,v⟩⟩)
  exact low ((J₀.tallAt_iff (gen.proper _ gr).1 f.name).mp ((k' _).mp h).2 U gen gr _ vy)

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
