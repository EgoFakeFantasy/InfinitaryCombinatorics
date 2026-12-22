import Formalizations.UniversalNull.StageSelection

/-! Keep at most k possible entries. Closure is under all small subsets and one actual full random extension at every small positive order. The ground set need not be transitive. -/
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
open Forest Insertion Samples BooleanZF Compression Support
open RandomInput Samples.Pricing
variable {Γ Δ Ω Θ Ξ Φ Ψ : M.Domain}
    (ia : M.IsInfiniteCardinal pairs w a) (sk : Ground.Level_d pairs a k)
    (ik : M.IsInfiniteCardinal pairs w k)

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate RoomStep_d / roomStep_m (w P u a E Y) in M using I₀ :=
  ⟪E ⊆ Y ∧ (∀ L, L ⊆ E → Formula.satisfies_cardinalLessOrEqual_iff(L,a) → L ∈ Y) ∧
    stageCover_sat_l(w,P,u,a,E,Y)⟫

set_predicate RoomMove_d / roomMove_m (Y s w P u a k Γ) bound in M using I₀ :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(Y,k) ∧ ∃ E, Γ ⊆ E ∧
    (∀ i V, entry_sat_l(i,V,s) → V ⊆ E) ∧ RoomStep_d(w,P,u,a,E,Y)⟫

set_predicate Room_d / room_m (w P u a k Γ Ξ) in M using I₀ :=
  ⟪Γ ⊆ Ξ ∧ Formula.satisfies_cardinalLessOrEqual_iff(Ξ,k) ∧ RoomStep_d(w,P,u,a,Ξ,Ξ)⟫
end

include hw ia sk ik in
theoremₛ room_step (P u : M.Domain) (se : card E k) : ∃ Y, card Y k ∧ RoomStep_d pairs w P u a E Y := by
  obtainₛ A,cut := ⟪L ∈ 𝒫(E) | Formula.satisfies_cardinalLessOrEqual_iff(L,a)⟫ using pairs
  have size := small_subsets Z hw ik sk (CantorMass.refl Z a) se (fun _ h => (cut _).mp h)
  obtain_dep ⟨B,sb,get⟩ := select_stages Z hw ia ik P u se
    (CantorMass.inc Z (sk.1.1.1.transitive.memberSubset sk.1.2.1))
  obtainₛ V,un := ⟪E ∪ A⟫
  obtainₛ Y,yn := ⟪V ∪ B⟫
  refine ⟨Y,ZF.infinite_union_two_l pairs zf hw ik
    (ZF.infinite_union_two_l pairs zf hw ik se size un) sb yn,
    fun _ h => (yn _).mpr (.inl ((un _).mpr (.inl h))),
    fun _ l b => (yn _).mpr (.inl ((un _).mpr (.inr ((cut _).mpr ⟨l,b⟩)))),?_⟩
  intro d hd ex
  obtain_dep ⟨H,O,r,hb,ob⟩ := get d hd ex
  exact ⟨H,O,r,fun _ h => (yn _).mpr (.inr (hb _ h)),(yn _).mpr (.inr ob)⟩

include hw ia sk in
theoremₛ make_room (P u : M.Domain) (size : card Γ k) :
    ∃ Ξ, Room_d pairs w P u a k Γ Ξ := by
  have rk := ZFC.cardinal_succ_regular_l pairs Z hw ia sk.1
  have ik : M.IsInfiniteCardinal pairs w k := ⟨sk.1.1,CantorMass.trans Z ia.2
    (CantorMass.inc Z (rk.1.1.transitive.memberSubset sk.1.2.1))⟩
  let ρ := ((((((Definable.nilEnv Γ).push Γ).push k).push a).push u).push P).push w
  let φ : BinarySchema 6 := {code := closedₛ[roomMove_m_freeClosed] roomMove_m}
  have read s Y : φ.denote ρ s Y ↔ RoomMove_d pairs Y s w P u a k Γ :=
    readₛ roomMove_sat_l pairs Z.1 zf ((ρ.push s).push Y)
  have step {s i} (run : M.IsRecursiveSequence pairs (φ.denote ρ) s i) (j Y : M.Domain) (jy : ent j Y s) :
      card Y k ∧ ∃ E, M.MemberSubset Γ E ∧ (∀ l V, M.mem l j → ent l V s → M.MemberSubset V E) ∧
        RoomStep_d pairs w P u a E Y := by
    obtain_dep ⟨t,res,go⟩ := run.2 j ((run.1.2.2 _).mpr ⟨Y,jy⟩) Y jy
    obtain_dep ⟨sy,E,ge,prev,next⟩ := (read t Y).mp go
    exact ⟨sy,E,ge,fun _ _ lj lv => prev _ _ ((res.2 _ _).mpr ⟨lj,lv⟩),next⟩
  have pool {s i} (run : M.IsRecursiveSequence pairs (φ.denote ρ) s i) (si : card i k) :
      ∃ H, card H k ∧ ∀ x, M.mem x H ↔ ∃ j Y, ent j Y s ∧ M.mem x Y := by
    obtainₛ G,ran := ⟪ranₛ(s)⟫ via run.1.2.1,run.1.2.2
    have fs : fn s i G := by
      refine ⟨run.1.2.1,run.1.2.2,?_⟩
      intro j hj
      obtain_dep ⟨Y,jy⟩ := (run.1.2.2 _).mp hj
      exact ⟨Y,(ran _).mpr ⟨j,jy⟩,jy⟩
    obtainₛ H,un := ⟪⋃G⟫
    refine ⟨H,ZFC.infinite_union_l pairs Z hw ik (CantorMass.trans Z (family_size Z fs ran) si) un ?_,?_⟩
    · intro Y yg
      obtain_dep ⟨_,jy⟩ := (ran _).mp yg
      exact (step run _ _ jy).1
    intro x
    refine (un _).trans ?_
    constructor
    · rintro ⟨Y,yg,xy⟩
      obtain_dep ⟨j,jy⟩ := (ran _).mp yg
      exact ⟨j,Y,jy,xy⟩
    exact fun ⟨j,Y,jy,xy⟩ => ⟨Y,(ran _).mpr ⟨j,jy⟩,xy⟩
  obtain_dep ⟨s,hs⟩ := ZFC.transfinite_dependent_choice_l pairs Z hw rk.1.1 φ ρ (by
    intro i t hi ht
    obtain_dep ⟨U,su,get⟩ := pool ht (CantorMass.inc Z (rk.1.1.transitive.memberSubset hi))
    obtainₛ E,un := ⟪Γ ∪ U⟫
    obtain_dep ⟨Y,sy,next⟩ := room_step Z hw ia sk ik P u
      (ZF.infinite_union_two_l pairs zf hw ik size su un)
    exact ⟨Y,(read _ _).mpr ⟨sy,E,fun _ hx => (un _).mpr (.inl hx),
      fun j V jv x hx => (un _).mpr (.inr ((get _).mpr ⟨j,V,jv,hx⟩)),next⟩⟩)
  obtain_dep ⟨Ξ,cap,get⟩ := pool hs (CantorMass.refl Z k)
  have lift j Y (jy : ent j Y s) : M.MemberSubset Y Ξ := fun _ h => (get _).mpr ⟨j,Y,jy,h⟩
  refine ⟨Ξ,?_,cap,fun _ h => h,?_,?_⟩
  · obtain_dep ⟨Y,ay⟩ := (hs.1.2.2 _).mp sk.1.2.1
    obtain_dep ⟨_,E,ge,_,next⟩ := step hs _ _ ay
    exact fun _ gx => lift _ _ ay _ (next.1 _ (ge _ gx))
  · intro L sub sl
    obtain_dep ⟨j,hj,cover⟩ := reach_small Z rk sk.1.2.1 sl (s := s) (by
      intro x hx
      obtain_dep ⟨i,V,iv,xv⟩ := (get _).mp (sub _ hx)
      exact ⟨i,(hs.1.2.2 _).mpr ⟨V,iv⟩,V,iv,xv⟩)
    obtain_dep ⟨Y,jy⟩ := (hs.1.2.2 _).mp hj
    obtain_dep ⟨_,E,_,prev,next⟩ := step hs _ _ jy
    refine lift _ _ jy _ (next.2.1 _ ?_ sl)
    intro x hx
    obtain_dep ⟨i,ij,V,iv,xv⟩ := cover _ hx
    exact prev _ _ ij iv _ xv
  intro d hd ex
  obtain_dep ⟨i,V,iv,dv⟩ := (get _).mp hd
  obtain_dep ⟨j,hj,ij⟩ := rk.isLimitOrdinal.2.2 i ((hs.1.2.2 _).mpr ⟨V,iv⟩)
  obtain_dep ⟨Y,jy⟩ := (hs.1.2.2 _).mp hj
  obtain_dep ⟨_,E,_,prev,next⟩ := step hs _ _ jy
  obtain_dep ⟨H,O,r,hy,oy⟩ := next.2.2 d (prev _ _ ij iv _ dv) ex
  exact ⟨H,O,r,fun _ h => lift _ _ jy _ (hy _ h),lift _ _ jy _ oy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
