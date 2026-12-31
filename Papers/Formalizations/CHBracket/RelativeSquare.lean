import Formalizations.CHBracket.RelativeBound
import Formalizations.CHBracket.RelativeSource

/-!
# One canonical coding of pairs inside and outside the source

A square collapse is computed in the source by KP with separation.
Its bounded certificate is absolute, so its graph evaluates the same
ordinal pairing as in the ambient structure.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

namespace Frame
variable (W : Frame (S := S) κ)

theorem square_iff (a x b f : W.X.Domain) :
    Oc_square_d a x b f ↔ Oc_square_d a.val x.val b.val f.val := by
  let ρ : Env W.X 4 := ⟨![a,x,b,f],fun _ => a⟩
  exact (oc_square_sat_l W.base ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((W.delta (oc_square_delta_l _ _ _ _) ρ).trans (oc_square_sat_l W.kp _ _ _ _ _))

theorem square :
    ∃ X Y F : W.X.Domain, Oc_square_d W.K X Y F ∧ Oc_square_d κ X.val Y.val F.val ∧
      S.MemberSubset Y.val κ := by
  have h := (W.ordinal_iff W.K).mpr W.ord
  obtain ⟨X,Y,F,c,_⟩ :=
    oc_admissible_square_l W.zf W.base W.separation W.forget W.inj W.full h
  have s := (W.square_iff _ _ _ _).mp c
  exact ⟨X,Y,F,c,s,square_initial W.zf W.start s⟩

end Frame

theorem grid_iff (k : S.Models KP) {X} (h : Oc_grid_d κ X) (p : S.Domain) :
    S.mem p X ↔ ∃ a, S.mem a κ ∧ ∃ b, S.mem b κ ∧ KPair_d S p a b :=
  (oc_grid_read_l k.1 (KP.exists_pair k)).mp h p

theorem code_total (z : S.Models ZF) (h : Start_d S κ) {a b}
    (i : S.mem a κ) (j : S.mem b κ) :
    ∃ c, S.mem c κ ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP z)) a b c := by
  let k := ZF.modelsKP z
  obtain ⟨X,g⟩ := ZF.exists_cartesianProduct z (kp_pair_l k) κ κ
  obtain ⟨Y,F,t⟩ := oc_square_exists_l z (cardinal k h).1 g
  obtain ⟨p,m,l⟩ := t.2.1.2 _ i _ j
  obtain ⟨c,u,v⟩ := t.2.2.2.1.2.1 _ m
  exact ⟨c,square_initial z h t c u,((t.codes_l z a b c).mpr ⟨_,m,l,v⟩).1⟩

def GridSubset (κ R : S.Domain) :=
  ∀ p, S.mem p R → ∃ a, S.mem a κ ∧ ∃ b, S.mem b κ ∧ KPair_d S p a b

theorem grid_code (z : S.Models ZF) (h : Start_d S κ) (R : S.Domain) :
    ∃ A, S.MemberSubset A κ ∧ ∀ p a b c, S.mem a κ → S.mem b κ → KPair_d S p a b →
      Oc_pair_d (kp_pair_l (ZF.modelsKP z)) a b c → (S.mem p R ↔ S.mem c A) := by
  let I := kp_pair_l (ZF.modelsKP z)
  obtainₛ A, t := ⟪c ∈ κ | ∃ a b, Rd_entry_d(a,b,R) ∧ oc_pair_sat_l(a,b,c)⟫ using I
  refine ⟨A,fun x m => ((t x).mp m).1,?_⟩
  intro p a b c i j e f
  rw [t c]
  constructor
  · intro m
    obtain ⟨d,n,q⟩ := code_total z h i j
    exact ⟨oc_pair_unique_l I z q f ▸ n,a,b,⟨p,e,m⟩,f⟩
  rintro ⟨_,a',b',⟨p',e',m⟩,u⟩
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I z u f
  exact kpair_unique_l S z.1 e' e ▸ m

end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
