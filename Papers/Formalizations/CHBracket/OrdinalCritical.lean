import Formalizations.CHBracket.OrdinalEmbeddings

/-!
# A critical point cuts out the original poset exactly

First fix each short row using its ordinal bound. Next use countable
support and the absence of a countable cofinal sequence at the critical
point. Together these give equality, including the old order.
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

set_predicate Cap_d / cap_m (B L i b) in S :=
  ⟪∀ p ∈ B, rd_entry0_sat_l(i,p,L) → p ∈ b⟫

theorem cap_delta {n} (B L i b : Term n) : (cap_m B L i b).IsDelta0 :=
  .forallMem _ <| .imp (rd_entry0_delta_l ..) (.mem ..)

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem cap (B L i b : M.X.Domain) :
    Cap_d (S := M.X) B L i b ↔ Cap_d (S := S) B.val L.val i.val b.val := by
  let ρ : Env M.X 4 := ⟨![B,L,i,b],fun _ => B⟩
  exact (cap_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((M.delta (cap_delta ..) ρ).trans (cap_sat_l M.z.1 _ _ _ _ _))

end TransitiveModel

namespace Embedding
variable {M N : TransitiveModel S} (e : Embedding M N)
variable {i p q : S.Domain}

theorem cap (B L i b : M.X.Domain) :
    Cap_d (S := S) B.val L.val i.val b.val ↔
      Cap_d (S := S) (e.map B).val (e.map L).val (e.map i).val (e.map b).val := by
  let ρ : Env M.X 4 := ⟨![B,L,i,b],fun _ => B⟩
  rw [← M.cap B L i b,← N.cap (e.map B) (e.map L) (e.map i) (e.map b)]
  exact (cap_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((e.transfer (cap_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ).trans
      (cap_sat_l N.ext _ _ _ _ _))

def Fixes (k : M.X.Domain) : Prop :=
  ∀ x (m : S.mem x k.val), (e.map ⟨x,M.down k.property m⟩).val = x

variable {k B R L : M.X.Domain} (f : e.Fixes k)
include f

theorem point (m : S.mem p k.val) (X : M.X.Domain) :
    S.mem p X.val ↔ S.mem p (e.map X).val := by
  have t := e.mem ⟨p,M.down k.property m⟩ X
  rw [f p m] at t
  exact t

theorem edge (m : S.mem p k.val) (n : S.mem q k.val) (X : M.X.Domain) :
    Rd_entry_d p q X.val ↔ Rd_entry_d p q (e.map X).val := by
  have t := e.entry ⟨p,M.down k.property m⟩ ⟨q,M.down k.property n⟩ X
  rw [f p m,f q n] at t
  exact t

variable (s : Laws_d (S := S) k.val B.val R.val L.val)
include s

theorem short (ord : S.IsOrdinal k.val) (ik : S.mem i k.val) :
    S.mem p B.val ∧ Rd_entry_d i p L.val ↔
      S.mem p (e.map B).val ∧ Rd_entry_d i p (e.map L).val := by
  have eq (m : S.mem p k.val) :=
    and_congr (e.point f m B) (e.edge f ik m L)
  constructor
  · exact fun h => (eq (s.2.1.1 p h.1)).mp h
  intro h
  obtain ⟨b,bk,c⟩ := s.2.1.2.2.2 i ik
  have cap := (e.cap B L ⟨i,M.down k.property ik⟩ ⟨b,M.down k.property bk⟩).mp c
  rw [f i ik,f b bk] at cap
  exact (eq (ord.transitive b bk p (cap p h.1 h.2))).mpr h

theorem exact_cut (ord : S.IsOrdinal k.val)
    (move : S.mem k.val (e.map k).val)
    (ne : S.mem w k.val) (t : Tall_d (S := S) w k.val)
    (u : Support_d (S := S) w (e.map k).val (e.map B).val (e.map L).val) (x : S.Domain) :
    S.mem x B.val ↔ S.mem x (e.map B).val ∧ Rd_entry_d k.val x (e.map L).val := by
  constructor
  · intro a
    obtain ⟨i,ik,v⟩ := s.2.1.2.1 x a
    obtain ⟨b,c⟩ := (e.short f s ord ik).mp ⟨a,v⟩
    exact ⟨b,((e.laws _ _ _ _).mp s).2.1.2.2.1 _ move i ik x b c⟩
  rintro ⟨a,b⟩
  obtain ⟨g,h,j⟩ := u _ move w ne x a b
  obtain ⟨d,m,y⟩ := t g h
  exact ((e.short f s ord m).mpr ⟨a,j _ m y⟩).1

end Embedding
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
