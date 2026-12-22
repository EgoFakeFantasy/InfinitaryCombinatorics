import Formalizations.UniversalNull.RelativeDense

/-! A lift of a prescribed generic along a regular map. The starting
condition can be chosen anywhere in its external quotient. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open YesMetaZFC.Model.Forcing
variable {Γ : M.Domain → Prop}
variable (src : Cond_order_d M B R z) (dst : Cond_order_d M D V D)
    (reg : Reg_map_d M B R z D V D F) (gen : Generic_d M B R z Γ)

include Z src dst reg gen in
theoremₛ prescribed_generic (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hx : CompatibleWith M D V F Γ x) :
    ∃ Λ, Generic_d M D V D Λ ∧ Λ x ∧ ∀ p y, ent p y F → (Γ p ↔ Λ y) := by
  let A := {q : M.Domain // CompatibleWith M D V F Γ q}
  let Q : PO_pre A := {
    le := fun p q => ent p.val q.val V
    le_refl := fun p => dst.refl p.val p.property.1
    le_trans := fun {p q r} => dst.trans _ _ _ p.property.1 q.property.1 r.property.1 }
  let goal (n : Nat) (p : A) := Dense_set_d M D V D (enum n) → M.mem p.val (enum n)
  have dense n : Q.Dense_l (goal n) := by
    intro p
    by_cases yes : Dense_set_d M D V D (enum n)
    · obtain_dep ⟨q,act,qp,qe⟩ := relative_dense Z src dst reg gen p.property yes
      exact ⟨⟨q,act⟩,qp,fun _ => qe⟩
    exact ⟨p,Q.le_refl p,fun h => (yes h).elim⟩
  obtain_dep ⟨G,gx,hit⟩ := generic_countable_l Q goal dense (⟨x,hx⟩ : A)
  let Λ (p : M.Domain) := ∃ q : A, G.mem q ∧ q.val = p
  have admissible p (gp : Λ p) : CompatibleWith M D V F Γ p := by
    obtain ⟨q,_,rfl⟩ := gp
    exact q.property
  have ok p (gp : Λ p) : M.mem p D ∧ p ≠ D :=
    ⟨(admissible p gp).1,fun eq => KP.mem_irrefl_d kp D (eq ▸ (admissible p gp).1)⟩
  have lx : Λ x := ⟨⟨x,hx⟩,gx,rfl⟩
  have dir p q (lp : Λ p) (lq : Λ q) : ∃ r, Λ r ∧ ent r p V ∧ ent r q V := by
    obtain ⟨a,ha,rfl⟩ := lp
    obtain ⟨b,hb,rfl⟩ := lq
    obtain_dep ⟨r,gr,ra,rb⟩ := G.directed ha hb
    exact ⟨r.val,⟨r,gr,rfl⟩,ra,rb⟩
  have generic : Generic_d M D V D Λ := by
    refine ⟨ok,⟨x,lx⟩,?_,dir,?_⟩
    · rintro _ y ⟨p,gp,rfl⟩ hy py
      have act : CompatibleWith M D V F Γ y := by
        refine ⟨hy,?_⟩
        intro q gq v qv
        obtain_dep ⟨u,up,uv⟩ := p.property.2 q gq v qv
        exact ⟨u,⟨up.1,up.2.1,dst.trans _ _ _ up.1 p.property.1 hy up.2.2 py⟩,uv⟩
      exact ⟨⟨y,act⟩,G.upward gp py,rfl⟩
    intro p lp E denseE
    obtain_dep ⟨W,sw,read⟩ := dense_globalize_l zf dst (ok _ lp).1 denseE
    obtain ⟨n,rfl⟩ := onto W
    obtain_dep ⟨q,gq,hq⟩ := hit n
    have lq : Λ q.val := ⟨q,gq,rfl⟩
    rcases ((read _).mp (hq sw)).2.2 with no|yes
    · obtain_dep ⟨r,lr,rq,rp⟩ := dir _ _ lq lp
      exact (no ⟨r,⟨(ok _ lr).1,(ok _ lr).2,rq⟩,rp⟩).elim
    exact ⟨q.val,lq,yes.2⟩
  refine ⟨Λ,generic,lx,?_⟩
  intro p y py
  constructor
  · intro gp
    exact (generic.mem_iff_compatible_l zf dst (reg.domain _ _ py).2.2.1).mpr
      fun u lu => (admissible _ lu).2 p gp y py
  intro ly
  apply (gen.mem_iff_compatible_l zf src (reg.domain _ _ py).1).mpr
  intro q gq
  obtain_dep ⟨u,qu⟩ := reg.total q (gen.proper _ gq).1 (gen.proper _ gq).2
  obtain_dep ⟨t,ty,tu⟩ := (admissible _ ly).2 _ gq _ qu
  exact reg.compat _ _ _ _ qu py ⟨t,⟨ty.1,ty.2.1,tu⟩,ty.2.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
