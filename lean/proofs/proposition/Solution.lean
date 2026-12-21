-- trureturing-ref: be8eb694f6dca314c6079d297ed6aa45725b698a
import Target
import D5.S3.Quantum.Algebra.DegeneracyGraphMonomialBasis

open scoped BigOperators
open D5.S3.Quantum.Algebra.DegeneracyGraphDeterminant

universe u

noncomputable local instance {L : ℕ} (T : SourceTree L) :
    Fintype (Exponents T) := by
  unfold Exponents
  infer_instance

noncomputable local instance {n : ℕ} (T : SourceTree (n + 1)) :
    Fintype (Columns T) := by
  unfold Columns
  infer_instance

private def ancestorTo {L : ℕ} (T : KempRamgoolamGraph L)
    (j : ℕ) (hj : j ≤ L) (v : T.Node ⟨j, Nat.lt_succ_of_le hj⟩)
    (i : ℕ) (hi : i ≤ j) : T.Node ⟨i, Nat.lt_succ_of_le (hi.trans hj)⟩ :=
  if h : i < j then
    T.parent ⟨i, h.trans_le hj⟩
      (ancestorTo T j hj v (i + 1) (Nat.succ_le_of_lt h))
  else by
    have heq : i = j := by omega
    subst i
    exact v
termination_by j - i
decreasing_by omega

private theorem ancestorTo_self {L : ℕ} (T : KempRamgoolamGraph L)
    (i : ℕ) (hi : i ≤ L) (v : T.Node ⟨i, Nat.lt_succ_of_le hi⟩) :
    ancestorTo T i hi v i le_rfl = v := by
  rw [ancestorTo, dite_eq_right (Nat.lt_irrefl i)]

private theorem ancestorTo_parent {L : ℕ} (T : KempRamgoolamGraph L)
    (i : Fin L) (v : T.Node i.succ) :
    ancestorTo T (i.val + 1) (Nat.succ_le_of_lt i.isLt) v i.val
      (Nat.le_succ _) = T.parent i v := by
  rw [ancestorTo, dite_eq_left (Nat.lt_succ_self i.val), ancestorTo_self]

private theorem ancestorTo_trans {L : ℕ} (T : KempRamgoolamGraph L)
    (k : ℕ) (hk : k ≤ L) (v : T.Node ⟨k, Nat.lt_succ_of_le hk⟩)
    (j : ℕ) (hjk : j ≤ k) (i : ℕ) (hij : i ≤ j) :
    ancestorTo T j (hjk.trans hk) (ancestorTo T k hk v j hjk) i hij =
      ancestorTo T k hk v i (hij.trans hjk) := by
  by_cases h : i < j
  · have hik : i < k := h.trans_le hjk
    conv_lhs => rw [ancestorTo, dite_eq_left h]
    conv_rhs => rw [ancestorTo, dite_eq_left hik]
    exact congrArg (T.parent ⟨i, hik.trans_le hk⟩)
      (ancestorTo_trans T k hk v j hjk (i + 1) (Nat.succ_le_of_lt h))
  · have heq : i = j := by omega
    subst i
    rw [ancestorTo_self]
termination_by j - i
decreasing_by omega

private theorem ancestorTo_surjective {L : ℕ} (T : KempRamgoolamGraph L)
    (j : ℕ) (hj : j ≤ L) (i : ℕ) (hi : i ≤ j) :
    Function.Surjective (fun v => ancestorTo T j hj v i hi) := by
  intro a
  by_cases h : i < j
  · obtain ⟨b, hb⟩ := T.parent_surjective ⟨i, h.trans_le hj⟩ a
    obtain ⟨v, hv⟩ := ancestorTo_surjective T j hj (i + 1) (Nat.succ_le_of_lt h) b
    change ancestorTo T j hj v (i + 1) (Nat.succ_le_of_lt h) = b at hv
    refine ⟨v, ?_⟩
    change ancestorTo T j hj v i hi = a
    rw [ancestorTo, dite_eq_left h]
    exact (congrArg (T.parent ⟨i, h.trans_le hj⟩) hv).trans hb
  · have heq : i = j := by omega
    subst i
    exact ⟨a, ancestorTo_self T j hj a⟩
termination_by j - i
decreasing_by omega

private theorem ancestorTo_leaf {L : ℕ} (T : KempRamgoolamGraph L)
    (b : T.Leaf) (i : ℕ) (hi : i ≤ L) :
    ancestorTo T L le_rfl b i hi = T.ancestor i hi b := by
  by_cases h : i < L
  · rw [ancestorTo, dite_eq_left h, KempRamgoolamGraph.ancestor, dite_eq_left h]
    exact congrArg (T.parent ⟨i, h⟩)
      (ancestorTo_leaf T b (i + 1) (Nat.succ_le_of_lt h))
  · have heq : i = L := by omega
    subst i
    rw [ancestorTo_self, KempRamgoolamGraph.ancestor, dite_eq_right (Nat.lt_irrefl L)]
termination_by L - i
decreasing_by omega

private abbrev portalTree {L : ℕ} (T : KempRamgoolamGraph L) : SourceTree L where
  V := T.Node
  fintypeV := fun _ => inferInstance
  linearOrderV := fun _ => inferInstance
  rootSubsingleton := by
    change Subsingleton (Fin (T.size 0))
    rw [T.root_size]
    infer_instance
  rootNonempty := by
    change Nonempty (Fin (T.size 0))
    rw [T.root_size]
    infer_instance
  ancestor {i j} hij v := ancestorTo T j.val (Nat.le_of_lt_succ j.isLt) v i.val hij
  ancestor_self i v := ancestorTo_self T i.val (Nat.le_of_lt_succ i.isLt) v
  ancestor_trans {i j k} hij hjk v :=
    ancestorTo_trans T k.val (Nat.le_of_lt_succ k.isLt) v j.val hjk i.val hij
  ancestor_surjective {i j} hij :=
    ancestorTo_surjective T j.val (Nat.le_of_lt_succ j.isLt) i.val hij
  label := T.label
  sibling_injective i p q hp hx := by
    change ancestorTo T (i.val + 1) _ p i.val _ =
      ancestorTo T (i.val + 1) _ q i.val _ at hp
    rw [ancestorTo_parent, ancestorTo_parent] at hp
    exact T.sibling_injective i p q hp hx

private theorem portal_parent {L : ℕ} (T : KempRamgoolamGraph L) (i : Fin L)
    (v : T.Node i.succ) : (portalTree T).parent i v = T.parent i v :=
  ancestorTo_parent T i v

private theorem portal_survives {L : ℕ} (T : KempRamgoolamGraph L) (d : Fin L → ℕ)
    (i : ℕ) (hi : i ≤ L) (v : T.Node ⟨i, Nat.lt_succ_of_le hi⟩) :
    Survives (portalTree T) d ⟨i, Nat.lt_succ_of_le hi⟩ v ↔ v ∈ T.retained d i hi := by
  classical
  by_cases h : i < L
  · let j : Fin L := ⟨i, h⟩
    have hfilter : survivingChildren (portalTree T) d j v =
        (T.retained d (i + 1) (Nat.succ_le_of_lt h)).filter (fun w => T.parent j w = v) := by
      refine Finset.ext fun w => ?_
      have hnext : Survives (portalTree T) d j.succ w ↔
          w ∈ T.retained d (i + 1) (Nat.succ_le_of_lt h) :=
        portal_survives T d (i + 1) (Nat.succ_le_of_lt h) w
      calc
        w ∈ survivingChildren (portalTree T) d j v ↔
            (portalTree T).parent j w = v ∧ Survives (portalTree T) d j.succ w := by
          simp only [survivingChildren, Finset.mem_filter, Finset.mem_univ, true_and]
        _ ↔ T.parent j w = v ∧ w ∈ T.retained d (i + 1) (Nat.succ_le_of_lt h) :=
          and_congr (by rw [portal_parent T j w]) hnext
        _ ↔ w ∈ T.retained d (i + 1) (Nat.succ_le_of_lt h) ∧ T.parent j w = v :=
          and_comm
        _ ↔ w ∈ (T.retained d (i + 1) (Nat.succ_le_of_lt h)).filter
            (fun w => T.parent j w = v) := by
          simp only [Finset.mem_filter]
    rw [KempRamgoolamGraph.retained, dite_eq_left h]
    change Survives (portalTree T) d j.castSucc v ↔
      v ∈ Finset.univ.filter (fun a =>
        d j ≤ ((T.retained d (i + 1) (Nat.succ_le_of_lt h)).filter
          (fun w => T.parent j w = a)).card)
    rw [survives_step_iff, hfilter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · have heq : i = L := by omega
    subst i
    rw [KempRamgoolamGraph.retained, dite_eq_right (Nat.lt_irrefl L)]
    have hbottom : Survives (portalTree T) d (Fin.last L) v :=
      @Survives.bottom L (portalTree T) d v
    exact ⟨fun _ => Finset.mem_univ _, fun _ => hbottom⟩
termination_by L - i
decreasing_by omega

private theorem maxChildren_le_size {L : ℕ} (T : KempRamgoolamGraph L) (i : Fin L) :
    T.maxChildren i ≤ T.size i.succ := by
  unfold KempRamgoolamGraph.maxChildren
  apply Finset.sup_le
  intro a _
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card
      (Finset.filter_subset (fun b => T.parent i b = a) Finset.univ)

private theorem maxChildren_pos {L : ℕ} (T : KempRamgoolamGraph L) (i : Fin L) :
    0 < T.maxChildren i := by
  classical
  let S := portalTree T
  let root : S.V 0 := Classical.choice S.rootNonempty
  obtain ⟨b, _⟩ := S.ancestor_surjective (Fin.zero_le i.succ) root
  have hfiber : 0 <
      (Finset.univ.filter (fun v => T.parent i v = T.parent i b)).card := by
    exact Finset.card_pos.mpr ⟨b, by simp⟩
  unfold KempRamgoolamGraph.maxChildren
  exact hfiber.trans_le
    (Finset.le_sup (f := fun a => (Finset.univ.filter fun v => T.parent i v = a).card)
      (Finset.mem_univ (T.parent i b)))

private theorem threshold_le_maxChildren {L : ℕ} (T : KempRamgoolamGraph L)
    (d : Fin L → ℕ) (hd : ∀ i, 0 < d i)
    {k : Fin (L + 1)} {v : T.Node k} (hv : Survives (portalTree T) d k v)
    (i : Fin L) (hki : k ≤ i.castSucc) : d i ≤ T.maxChildren i := by
  classical
  obtain ⟨a, _, ha⟩ := survives_descendant (portalTree T) d hd hki hv
  have hsubset : survivingChildren (portalTree T) d i a ⊆
      Finset.univ.filter (fun b => T.parent i b = a) := by
    intro b hb
    simp only [survivingChildren, Finset.mem_filter, Finset.mem_univ, true_and,
      portal_parent] at hb ⊢
    exact hb.1
  unfold KempRamgoolamGraph.maxChildren
  exact ((survives_step_iff (portalTree T) d i a).mp ha).trans
    ((Finset.card_le_card hsubset).trans
      (Finset.le_sup (f := fun a => (Finset.univ.filter fun v => T.parent i v = a).card)
        (Finset.mem_univ a)))

private theorem mem_survivalSet {L : ℕ} (S : SourceTree L) (th : Fin L → ℕ) (i : Fin (L + 1))
    (v : S.V i) : v ∈ survivalSet S th i ↔ Survives S th i v := by
  unfold survivalSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem retained_root_iff {n : ℕ} (T : KempRamgoolamGraph (n + 1))
    (d : Fin (n + 1) → ℕ) (r : T.Node ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩) :
    r ∈ T.retained d 0 (Nat.zero_le _) ↔
      d ⟨0, Nat.zero_lt_succ n⟩ ≤ (T.retained d 1 (by omega)).card := by
  rw [KempRamgoolamGraph.retained, dite_eq_left (Nat.zero_lt_succ n)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.filter_true_of_mem]
  intro b _
  exact @Subsingleton.elim _ (portalTree T).rootSubsingleton _ _

private theorem portal_sourceS {n : ℕ} (T : KempRamgoolamGraph (n + 1))
    (m : Exponents (portalTree T)) :
    sourceS (portalTree T) m = T.retained (sourceThreshold (portalTree T) m) 1 (by omega) := by
  ext v
  exact (mem_survivalSet (portalTree T) (sourceThreshold (portalTree T) m) (Fin.succ 0) v).trans
    (portal_survives T (sourceThreshold (portalTree T) m) 1 (by omega) v)

private def liftPortalExponents {L : ℕ} (T : KempRamgoolamGraph L) (m : T.Exponents) :
    Exponents (portalTree T) :=
  fun i => ⟨(m i).val, by
    change (m i).val < Fintype.card (Fin (T.size i.succ))
    rw [Fintype.card_fin]
    exact (m i).isLt.trans_le (maxChildren_le_size T i)⟩

private noncomputable def portalColumns {n : ℕ} (T : KempRamgoolamGraph (n + 1)) :
    T.Column ≃ Columns (portalTree T) where
  toFun m := ⟨liftPortalExponents T m.val, by
    classical
    have hr : 0 < (T.retained (sourceThreshold (portalTree T) (liftPortalExponents T m.val))
        0 (Nat.zero_le _)).card := by
      have h := m.property
      simp only [KempRamgoolamGraph.columnSet, Finset.mem_filter, Finset.mem_univ,
        true_and] at h
      exact h
    obtain ⟨r, hroot⟩ := Finset.card_pos.mp hr
    have hm := (retained_root_iff T _ r).mp hroot
    rw [portal_sourceS]
    exact Nat.lt_of_succ_le hm⟩
  invFun m := by
    classical
    let S := portalTree T
    let d := sourceThreshold S m.val
    let root : S.V 0 := Classical.choice S.rootNonempty
    have hcard : d 0 ≤ (T.retained d 1 (by omega)).card := by
      rw [← portal_sourceS T m.val]
      exact Nat.succ_le_of_lt m.property
    have hr := (retained_root_iff T d root).mpr hcard
    have hs : Survives S d 0 root := (portal_survives T d 0 (Nat.zero_le _) root).mpr hr
    let x : T.Exponents := fun i =>
      ⟨(m.val i).val, Nat.lt_of_succ_le
        (threshold_le_maxChildren T d (fun j => Nat.succ_pos _) hs i (Fin.zero_le _))⟩
    have hx : (fun i => (x i).val + 1) = d := rfl
    refine ⟨x, ?_⟩
    simp only [KempRamgoolamGraph.columnSet, Finset.mem_filter, Finset.mem_univ, true_and, hx]
    exact Finset.card_pos.mpr ⟨root, hr⟩
  left_inv m := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    rfl
  right_inv m := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    rfl

private noncomputable def portalTailSet {L : ℕ} (T : KempRamgoolamGraph L) (i : Fin L)
    (p q : T.Node i.succ) : Finset T.Exponents := by
  classical
  exact Finset.univ.filter fun m =>
    let roots := T.retained (fun j => (m j).val + 1) (i.val + 1) (Nat.succ_le_of_lt i.isLt)
    (∀ j : Fin L, j ≤ i → (m j).val = 0) ∧ p ∈ roots ∧ q ∈ roots

private noncomputable def portalTailWitness {L : ℕ} (T : KempRamgoolamGraph L)
    (i : Fin L) (p q : T.Node i.succ) :
    ↥(portalTailSet T i p q) ≃ AmbientPairTailWitness (portalTree T) i p q where
  toFun m := ⟨liftPortalExponents T m.val, by
    have hm : (∀ j : Fin L, j ≤ i → (liftPortalExponents T m.val j).val = 0) ∧
        p ∈ T.retained (sourceThreshold (portalTree T) (liftPortalExponents T m.val))
          (i.val + 1) (Nat.succ_le_of_lt i.isLt) ∧
        q ∈ T.retained (sourceThreshold (portalTree T) (liftPortalExponents T m.val))
          (i.val + 1) (Nat.succ_le_of_lt i.isLt) := by
      have h := m.property
      simp only [portalTailSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    refine ⟨hm.1, ?_, ?_⟩
    · exact (portal_survives T _ (i.val + 1) (Nat.succ_le_of_lt i.isLt) p).mpr hm.2.1
    · exact (portal_survives T _ (i.val + 1) (Nat.succ_le_of_lt i.isLt) q).mpr hm.2.2⟩
  invFun m := by
    let d := sourceThreshold (portalTree T) m.val
    have hbound (j : Fin L) : (m.val j).val < T.maxChildren j := by
      by_cases h : j ≤ i
      · rw [m.property.1 j h]
        exact maxChildren_pos T j
      · have hij : i.succ ≤ j.castSucc := by
          change ¬ j.val ≤ i.val at h
          change i.val + 1 ≤ j.val
          omega
        exact Nat.lt_of_succ_le
          (threshold_le_maxChildren T d (fun k => Nat.succ_pos _) m.property.2.1 j hij)
    let x : T.Exponents := fun j => ⟨(m.val j).val, hbound j⟩
    refine ⟨x, ?_⟩
    simp only [portalTailSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨m.property.1,
      (portal_survives T d (i.val + 1) (Nat.succ_le_of_lt i.isLt) p).mp m.property.2.1,
      (portal_survives T d (i.val + 1) (Nat.succ_le_of_lt i.isLt) q).mp m.property.2.2⟩
  left_inv m := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    rfl
  right_inv m := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    rfl

private theorem portal_multiplicity {L : ℕ} (T : KempRamgoolamGraph L) (i : Fin L)
    (pq : SourceSiblingPair (portalTree T) i) :
    T.multiplicity i pq.val.1 pq.val.2 = sourceExponent (portalTree T) i pq := by
  classical
  change (portalTailSet T i pq.val.1 pq.val.2).card = _
  rw [← Fintype.card_coe]
  unfold sourceExponent
  exact Fintype.card_congr
    ((portalTailWitness T i pq.val.1 pq.val.2).trans
      (sourcePairTailWitnessEquivAmbient (portalTree T) i pq.val.1 pq.val.2
        (ne_of_lt pq.property.1)).symm)

private theorem portal_product {L : ℕ} (T : KempRamgoolamGraph L) :
    T.factorProduct = sourceFactorProduct (portalTree T) := by
  classical
  unfold KempRamgoolamGraph.factorProduct sourceFactorProduct
  apply Fintype.prod_congr
  intro i
  let siblings (p : T.Node i.succ) : Finset (T.Node i.succ) :=
    Finset.univ.filter fun q => p < q ∧ T.parent i p = T.parent i q
  let factor (p q : T.Node i.succ) :=
    (T.label i p - T.label i q) ^ T.multiplicity i p q
  change (∏ p : T.Node i.succ, (siblings p).prod (factor p)) = _
  have hsubtype (p : T.Node i.succ) :
      (siblings p).prod (factor p) = ∏ q : ↥(siblings p), factor p q.val :=
    (Finset.prod_coe_sort (s := siblings p) (factor p)).symm
  simp_rw [hsubtype]
  rw [← Fintype.prod_sigma']
  let pairs : (Σ p : T.Node i.succ, ↥(siblings p)) ≃
      SourceSiblingPair (portalTree T) i :=
    { toFun := fun x => ⟨(x.1, x.2.val), by
        simpa only [siblings, Finset.mem_filter, Finset.mem_univ, true_and, portal_parent]
          using x.2.property⟩
      invFun := fun x => ⟨x.val.1, ⟨x.val.2, by
        simpa only [siblings, Finset.mem_filter, Finset.mem_univ, true_and, portal_parent]
          using x.property⟩⟩
      left_inv := fun ⟨p, q⟩ => rfl
      right_inv := fun ⟨pq, h⟩ => rfl }
  apply Fintype.prod_equiv pairs _ _
  intro x
  change (T.label i x.1 - T.label i x.2.val) ^ T.multiplicity i x.1 x.2.val =
    (T.label i x.1 - T.label i x.2.val) ^ sourceExponent (portalTree T) i (pairs x)
  rw [← portal_multiplicity T i (pairs x)]
  rfl

private theorem portal_entry {n : ℕ} (T : KempRamgoolamGraph (n + 1))
    (b : T.Leaf) (m : T.Column) :
    T.entry b m = RawM (portalTree T) b (portalColumns T m) := by
  unfold KempRamgoolamGraph.entry RawM
  apply Fintype.prod_congr
  intro i
  change T.label i (T.ancestor (i.val + 1) _ b) ^ (m.val i).val =
    T.label i (ancestorTo T (n + 1) le_rfl b (i.val + 1) _) ^ (m.val i).val
  rw [ancestorTo_leaf]

private theorem portal_monomial {n : ℕ} (T : KempRamgoolamGraph (n + 1))
    {A : Type u} [CommRing A] [Algebra ℂ A]
    (P : Module.Basis T.Leaf ℂ A) (m : T.Column) :
    T.monomial P m = sourceMonomial (portalTree T) P (portalColumns T m) := by
  classical
  unfold KempRamgoolamGraph.monomial sourceMonomial
  apply Fintype.prod_congr
  intro i
  change T.generator P i ^ (m.val i).val =
    sourceGenerator (portalTree T) P i ^ (m.val i).val
  congr 1
  unfold KempRamgoolamGraph.generator sourceGenerator
  apply Fintype.sum_congr
  intro a
  change T.label i a • T.nodeProjector P i a =
    T.label i a • sourceNodeProjector (portalTree T) P i a
  congr 1
  unfold KempRamgoolamGraph.nodeProjector sourceNodeProjector
  refine Finset.sum_congr (Finset.filter_congr fun b _ => ?_) fun _ _ => rfl
  exact Iff.of_eq (congrArg (· = a)
    (ancestorTo_leaf T b (i.val + 1) (Nat.succ_le_of_lt i.isLt)).symm)

/-- The two fixed Trureturing theorems transported to the frozen portal target. -/
theorem wishpool_solution : wishpool_target_prop.{u} := by
  classical
  unfold wishpool_target_prop
  intro n T _
  let S := portalTree T
  let c := portalColumns T
  let e : T.Leaf ≃ T.Column := (bottomColumnEquiv S).trans c.symm
  have hmatrix : T.matrix e = SourceSquare S := by
    ext b k
    change T.entry b (e k) = RawM S b (bottomColumnEquiv S k)
    simpa only [e, c, Equiv.trans_apply, Equiv.apply_symm_apply] using portal_entry T b (e k)
  obtain ⟨s, hs, hdet, hlast, hpos⟩ := sourceSquare_det_factorization S
  refine ⟨e, ⟨s, hs, ?_⟩, ?_, ?_⟩
  · rw [hmatrix, portal_product]
    exact hdet
  · intro i p q hpq hparent
    let pq : SourceSiblingPair S i := ⟨(p, q), hpq, by
      simpa only [S, portal_parent] using hparent⟩
    have hmult : T.multiplicity i p q = sourceExponent S i pq :=
      portal_multiplicity T i pq
    rw [hmult]
    refine ⟨hpos i pq, ?_⟩
    intro hi
    have heq : i = Fin.last n := Fin.ext hi
    subst i
    exact hlast pq
  · intro A _ _ P hP
    obtain ⟨B, hB, hforward, hinverse⟩ := source_monomial_basis_and_expansions S P hP
    refine ⟨B.reindex c.symm, ?_, ?_, ?_⟩
    · intro m
      simpa only [Module.Basis.reindex_apply, Equiv.symm_symm, hB] using
        (portal_monomial T P m).symm
    · intro m
      simp only [portal_monomial, portal_entry]
      exact hforward (c m)
    · intro b
      rw [hinverse b, hmatrix]
      refine Fintype.sum_equiv c.symm _ _ ?_
      intro m
      have hindex : e.symm (c.symm m) = (bottomColumnEquiv S).symm m := by
        change (bottomColumnEquiv S).symm (c (c.symm m)) = _
        rw [c.apply_symm_apply]
      simp only [hindex, Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
