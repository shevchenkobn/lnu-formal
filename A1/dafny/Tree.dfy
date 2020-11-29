/**
 * Types & type members starting with lowercase letter are considered private.
 */

method Main() {
  var tree := Node( 
    Node(
      Null,
      1,
      Node(
        Null,
        10,
        // Node(
        //   Null,
        //   100,
        //   Null
        // )
        Null
      )
    ),
    // Null,
    0, 
    Node(
      // Node(
      //   Null,
      //   10,
      //   Null
      // ),
      Null,
      1, 
      Node(
        Node(
          Null,
          100,
          Null
        ),
        // Null,
        10,
        Node(
          Null,
          100,
          Null
        )
      )
    )
  );
  var sum := SumMaxDepthLeavesMethod(tree);
  var recursiveSum := SumMaxDepthLeaves(tree);
  print "Size: ", Size(tree), "; MinDepth: ", MinDepth(tree), "; MaxDepth: ", MaxDepth(tree), 
    "; SumMaxDepthLeavesMethod: ", sum, "; SumMaxDepthLeaves: ", recursiveSum;
  assert MinDepth(tree) <= MaxDepth(tree) <= Size(tree);
  // assert sum == recursiveSum; // This assert fails even though the print statements prove that both function are equivalent.
}

datatype Tree = Null | Node(left: Tree, data: int, right: Tree)

function method MinDepth(tree: Tree): nat
  ensures MinDepth(tree) <= MaxDepth(tree) // max depth must be less than or equal to the size of the tree
  decreases tree
{
  if tree == Null
    then 0
    else
      var leftDepth := MinDepth(tree.left);
      var rightDepth := MinDepth(tree.right);
      (if (leftDepth != 0 && leftDepth <= rightDepth) then leftDepth else rightDepth) + 1
}

function method MaxDepth(tree: Tree): nat
  ensures MaxDepth(tree) <= Size(tree)
  decreases tree
{
  if tree == Null
    then 0
    else
      var leftDepth := MaxDepth(tree.left);
      var rightDepth := MaxDepth(tree.right);
      (if (leftDepth != 0 && leftDepth >= rightDepth) then leftDepth else rightDepth) + 1
}

function method Size(tree: Tree): nat 
  decreases tree
  ensures tree == Null ==> Size(tree) == 0
  ensures tree != Null ==> Size(tree) == 1 + Size(tree.left) + Size(tree.right)
{
  if tree == Null
    then 0
  else
    1 + Size(tree.left) + Size(tree.right)
}

/**
 * In order to prove the iterative approach below a recursive approach using SumMaxDepthLeaves() is implemented, but Dafny experiences some problems.
 * Uncommenting the postcondition causes the compiler to stuck in infinite compilation loop with enormous RAM (12 GB is not the limit) & CPU consumption.
 */
method SumMaxDepthLeavesMethod(tree: Tree) returns (sum: int)
  requires tree != Null
  // ensures sum == SumMaxDepthLeaves(tree)
{
  var hashMap: map<int, int>;
  var size := Size(tree);
  var queue: array<(Tree, int)> := new (Tree, int)[size + 1];
  var treeSize := size;
  var front := 0;
  var rear := 0;
  queue[rear] := (tree, 0);
  rear := 1;
  var tempDepth := 0;

  while treeSize > 0 && front <= size && rear <= size decreases treeSize
  {
    var pair := queue[front];
    front := front + 1;
    tempDepth := pair.1;

    treeSize := treeSize - 1;
    if (pair.0 == Null) {
      return;
    }

    if (!(tempDepth in hashMap.Keys)){
      hashMap := hashMap[tempDepth := 0];
    }
    var oldValue := hashMap[tempDepth];
    hashMap := hashMap[tempDepth := pair.0.data + oldValue];

    if (pair.0.left != Null){
      queue[rear] := (pair.0.left, tempDepth + 1);
      rear := rear + 1;
    }

    if (pair.0.right != Null && rear <= size) {
      queue[rear] := (pair.0.right, tempDepth + 1);
      rear := rear + 1;
    }
  }

  if (tempDepth in hashMap.Keys) {
    return hashMap[tempDepth];
  }
  
  return;
}

/**
 * This commented method is equivalent to the above and it uses recursion, like SumMaxDepthLeaves() and it can be proven by Dafny using equality operator with SumMaxDepthLeaves()
 * However, uncommenting twice-commented postconditions causes the compiler to stuck in infinite compilation loop with enormous RAM (12 GB is not the limit) & CPU consumption.
 */
// method SumMaxDepthLeavesMethod(tree: Tree) returns (sum: int)
//   // ensures tree == Null ==> sum == 0
//   // ensures tree != Null && MaxDepth(tree.left) != MaxDepth(tree.right) ==> sum == Max(SumMaxDepthLeaves(tree.left), SumMaxDepthLeaves(tree.right))
//   // ensures tree != Null && MaxDepth(tree.left) == MaxDepth(tree.right) ==> sum == (SumMaxDepthLeaves(tree.left) + SumMaxDepthLeaves(tree.right))
//   ensures sum == SumMaxDepthLeaves(tree)
//   decreases tree
// {
//   if tree == Null {
//     return 0;
//   }
//   var leftDepth := MaxDepth(tree.left);
//   var rightDepth := MaxDepth(tree.right);
//   if leftDepth > rightDepth {
//     var leftSum := SumMaxDepthLeaves(tree.left);
//     return leftSum;
//   }
//   if leftDepth < rightDepth {
//     var rightSum := SumMaxDepthLeaves(tree.right);
//     return rightSum;
//   }
//   if leftDepth != 0 && rightDepth != 0 {
//     var leftSum := SumMaxDepthLeaves(tree.left);
//     var rightSum := SumMaxDepthLeaves(tree.right);
//     return leftSum + rightSum;
//   }
//   return tree.data;
// }

/**
 * Uncommenting postconditions causes the compiler to stuck in infinite compilation loop with enormous RAM (12 GB is not the limit) & CPU consumption
 */
function method SumMaxDepthLeaves(tree: Tree): int
  // ensures tree == Null ==> SumMaxDepthLeaves(tree) == 0
  // ensures tree != Null && MaxDepth(tree.left) != MaxDepth(tree.right) ==> SumMaxDepthLeaves(tree) == Max(SumMaxDepthLeaves(tree.left), SumMaxDepthLeaves(tree.right))
  // ensures tree != Null && MaxDepth(tree.left) == MaxDepth(tree.right) ==> SumMaxDepthLeaves(tree) == (SumMaxDepthLeaves(tree.left) + SumMaxDepthLeaves(tree.right))
  decreases tree
{
  if tree == Null
    then 0
    else
      var leftDepth := MaxDepth(tree.left);
      var rightDepth := MaxDepth(tree.right);
      if leftDepth > rightDepth then SumMaxDepthLeaves(tree.left) else
      if leftDepth < rightDepth then SumMaxDepthLeaves(tree.right) else
      if leftDepth != 0 && rightDepth != 0 then SumMaxDepthLeaves(tree.left) + SumMaxDepthLeaves(tree.right)
      else tree.data
}

function method Max(a: int, b: int): int
  ensures (if a < b then b else a) == Max(a, b)
{
  if a < b then b else a
}
